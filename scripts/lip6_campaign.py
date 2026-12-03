#!/usr/bin/env python3
"""Deploy the working source snapshot and run the current campaign under OAR."""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import signal
import subprocess
import sys
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
RUNS = ROOT / "cluster" / "runs"
BIN = ROOT / "campaign-settle" / "campaign_settle"
DRIVER = ROOT / "campaign-settle" / "run.sh"
MANIFEST = "source-snapshot.json"
PREBUILT_PATHS = {
    "campaign_settle": "campaign-settle/campaign_settle",
    "lasso_check": "target/release/lasso_check",
    "lasso_check_tests": "target/release/lasso_check_tests",
}


def atomic_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(data, indent=2) + "\n")
    temp.replace(path)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_files():
    # Include untracked research sources, but never local binaries, credentials,
    # git internals, generated output, or macOS executables.
    files = [ROOT / name for name in ("Cargo.toml", "Cargo.lock", "README.md", "INSTALL.md")]
    for directory in ("src", "scripts", "proof", "results", "campaign", "campaign-dual",
                      "campaign-cover", "campaign-recheck", "campaign-settle", "cluster"):
        for path in (ROOT / directory).rglob("*"):
            rel = path.relative_to(ROOT / directory)
            if any(part in {"runs", "out", "target", "__pycache__"} for part in rel.parts):
                continue
            if path.is_file() and not path.is_symlink() and path.suffix in {
                ".rs", ".sh", ".py", ".pml", ".txt", ".json", ".md", ".offline-test"
            }:
                files.append(path)
    return sorted(set(files))


def ssh(host, command, interactive=False, check=True, **kwargs):
    # BatchMode must also apply to the ProxyJump gateway, where OpenSSH's
    # implicit subprocess otherwise tries an unavailable askpass program.
    batch = "no" if interactive else "yes"
    args = ["ssh", "-o", "BatchMode=" + batch, "-o", "ConnectTimeout=20", host, command]
    config = subprocess.check_output(["ssh", "-G", host], text=True)
    jump = next((line.split(maxsplit=1)[1] for line in config.splitlines()
                 if line.startswith("proxyjump ")), "none")
    if jump != "none":
        # Apply the same authentication mode to the gateway. -J keeps any
        # earlier hops when the configuration specifies a multi-hop jump.
        hops = jump.split(",")
        proxy = ["ssh", "-o", "BatchMode=" + batch, "-o", "ConnectTimeout=20"]
        if len(hops) > 1:
            proxy += ["-J", ",".join(hops[:-1])]
        proxy += ["-W", "%h:%p", hops[-1]]
        args[1:1] = ["-o", "ProxyCommand=" + shlex.join(proxy)]
    return subprocess.run(args, check=check, **kwargs)


def make_archive(archive, prebuilt=None):
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    files = source_files()
    manifest = {
        "created_utc": now,
        "git_head": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "files": {str(p.relative_to(ROOT)): digest(p) for p in files},
    }
    binaries = {}
    if prebuilt:
        prebuilt = Path(prebuilt)
        bundle = json.loads((prebuilt / "offline-bundle.json").read_text())
        for name, expected in bundle["sources"].items():
            if digest(ROOT / name) != expected:
                raise RuntimeError("Prebuilt binaries have different source: " + name + "; rebuild them")
        for name, destination in PREBUILT_PATHS.items():
            path = prebuilt / name
            if digest(path) != bundle["binaries"][name]:
                raise RuntimeError("Prebuilt binary changed: " + name)
            binaries[destination] = path
        binaries["offline-bundle.json"] = prebuilt / "offline-bundle.json"
        manifest["files"].update({name: digest(path) for name, path in binaries.items()})
        manifest["prebuilt"] = {"target": bundle["target"], "architecture": bundle["architecture"],
                                "rustc": bundle["rustc"]}
    encoded = json.dumps(manifest, sort_keys=True, indent=2).encode() + b"\n"
    snapshot_id = hashlib.sha256(encoded).hexdigest()[:12]
    with tempfile.TemporaryDirectory(prefix="lip6-deploy-") as temp:
        temp = Path(temp)
        (temp / MANIFEST).write_bytes(encoded)
        with tarfile.open(archive, "w:gz") as tar:
            for path in files:
                tar.add(path, arcname=str(path.relative_to(ROOT)))
            for name, path in binaries.items():
                tar.add(path, arcname=name)
            tar.add(temp / MANIFEST, arcname=MANIFEST)
    return now, snapshot_id


def deploy(args):
    with tempfile.TemporaryDirectory(prefix="lip6-deploy-") as temp:
        archive = Path(temp) / "source.tar.gz"
        now, snapshot_id = make_archive(archive, args.prebuilt)
        remote = args.remote_root.rstrip("/") + "/synth-light-" + now + "-" + snapshot_id
        parent = shlex.quote(str(Path(remote).parent))
        dest = shlex.quote(remote)
        command = "mkdir -p -- " + parent + " && mkdir -- " + dest + " && tar -xzf - -C " + dest
        with archive.open("rb") as stream:
            ssh(args.host, command, interactive=args.interactive, stdin=stream)
    record = RUNS / (now + "-" + snapshot_id + ".json")
    atomic_json(record, {"host": args.host, "remote": remote, "snapshot": snapshot_id})
    print("Deployed source snapshot to " + args.host + ":" + remote)
    print("Local deployment record: " + str(record))
    prompt_flag = " --interactive" if args.interactive else ""
    print("Submit: python3 scripts/lip6_campaign.py submit all" + prompt_flag +
          " --run-dir " + shlex.quote(remote))


def package(args):
    archive = Path(args.output).resolve()
    archive.parent.mkdir(parents=True, exist_ok=True)
    now, snapshot_id = make_archive(archive, args.prebuilt)
    print("Offline package: " + str(archive))
    print("Snapshot: " + now + "-" + snapshot_id)


def submit(args):
    with_validation = getattr(args, "with_validation", False)
    if with_validation and (args.mode not in {"census", "cover"} or args.after):
        raise RuntimeError("--with-validation requires census or cover, without --after")
    resume_submission = args.mode == "remaining" or (args.mode == "all" and args.after)
    if resume_submission:
        modes = ["census", "cover"]
    elif with_validation:
        modes = ["validation", args.mode]
    else:
        modes = ["validation", "census", "cover"] if args.mode == "all" else [args.mode]
    dependency = args.after
    submitted = []
    record = RUNS / ("submission-" + dependency + ".json") if dependency else None
    if record is not None and record.is_file():
        prior = json.loads(record.read_text())
        if prior["host"] != args.host or prior["remote"] != args.run_dir:
            raise RuntimeError("The existing submission record belongs to another deployment")
        if prior["shards"] != args.shards or prior["chunk"] != args.chunk:
            raise RuntimeError("Use the shard count and chunk size in " + str(record))
        submitted = prior["jobs"]
        if resume_submission:
            modes = [mode for mode in prior.get("requested_modes", ["census", "cover"])
                     if mode != "validation"]

    def save(pending, error=None):
        if record is not None:
            data = {"host": args.host, "remote": args.run_dir, "jobs": submitted,
                    "shards": args.shards, "chunk": args.chunk, "pending_modes": pending,
                    "requested_modes": modes,
                    "validation_job_id": dependency,
                    "submission_status": "partial" if pending else "complete"}
            if error:
                data["error"] = error
            atomic_json(record, data)

    for mode in modes:
        if resume_submission and any(job["mode"] == mode for job in submitted):
            job = next(job for job in submitted if job["mode"] == mode)
            print(f"Already submitted {mode}: OAR_JOB_ID={job['job_id']}", flush=True)
            continue
        cores = args.cover_cores if mode == "cover" else (4 if mode == "validation" else args.cores)
        wall = "4:00:00" if mode == "validation" else args.walltime
        command = "cd " + shlex.quote(args.run_dir) + " && mkdir -p cluster/runs/oar && "
        oar = ["oarsub", "-n", "synth-" + mode, "-l", f"/nodes=1/core={cores},walltime={wall}",
               "-p", args.property, "-O", f"cluster/runs/oar/{mode}.%jobid%.out",
               "-E", f"cluster/runs/oar/{mode}.%jobid%.err"]
        if dependency:
            oar += ["-a", dependency]
        worker = ["bash", "cluster/oar-worker.sh", mode, "--cores", str(cores),
                  "--shards", str(args.shards), "--chunk", str(args.chunk)]
        if mode == "cover":
            worker += cover_options(args)
        oar += [shlex.join(worker)]
        output = ssh(args.host, command + shlex.join(oar), interactive=args.interactive,
                     capture_output=True, text=True, check=False)
        print(output.stdout, end="", flush=True)
        print(output.stderr, end="", file=sys.stderr, flush=True)
        match = re.search(r"OAR_JOB_ID\s*=\s*(\d+)", output.stdout)
        if match:
            job = match.group(1)
            submitted.append({"mode": mode, "job_id": job, "cores": cores, "walltime": wall})
            if mode == "cover" and cover_options(args):
                submitted[-1]["cover_options"] = cover_options(args)
            if mode == "validation":
                dependency = job
            if record is None:
                record = RUNS / ("submission-" + job + ".json")
        pending = [name for name in modes if not any(job["mode"] == name for job in submitted)]
        if output.returncode or not match:
            error = f"{mode} submission failed (SSH/remote exit {output.returncode})"
            save(pending, error)
            location = " Accepted job IDs are saved in " + str(record) + "." if record else ""
            raise RuntimeError(error + ". See the output above." + location +
                               " Check `oarstat -u` before retrying: a lost connection may hide an accepted job.")
        save(pending)
    save([])
    print("Submission record: " + str(record))
    print("Both campaign workers check validation success; OAR -a alone does not imply success.")


def cover_options(args):
    """The worker arguments that say how the cover sweep is cut and what it covers.

    They go into the first lines of the results file, so a resubmission has to
    repeat them exactly: the checker refuses a file written with other ones.
    """
    options = []
    split = getattr(args, "cover_split", 0)
    only = getattr(args, "cover_only", "")
    if split:
        options += ["--cover-split", str(split)]
    if only:
        options += ["--cover-only", only]
    return options


def run_logged(name, argv, env, cwd=ROOT):
    path = RUNS / "logs" / (name + ".log")
    path.parent.mkdir(parents=True, exist_ok=True)
    print("Running " + shlex.join([str(a) for a in argv]) + "; log " + str(path), flush=True)
    with path.open("a") as stream:
        stream.write("\nSTART " + time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()) + "\n")
        stream.flush()
        process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            rc = process.wait()
        except BaseException:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            raise
    if rc:
        raise RuntimeError(f"{name} exited {rc}; see {path}")
    return path


def check_snapshot():
    path = ROOT / MANIFEST
    manifest = json.loads(path.read_text())
    for name, expected in manifest["files"].items():
        if digest(ROOT / name) != expected:
            raise RuntimeError("Snapshot changed: " + name + "; deploy a fresh directory")
    return digest(path)


def status(args):
    command = "cd " + shlex.quote(args.run_dir) + " && oarstat -u && "
    inspect = "from pathlib import Path; import json; " \
              "[print(str(p)+': '+json.dumps(json.loads(p.read_text()))) " \
              "for p in sorted(Path('cluster/runs').glob('*-status.json'))]"
    ssh(args.host, command + shlex.join(["python3", "-c", inspect]), interactive=args.interactive)


def worker(args):
    if not os.environ.get("OAR_JOB_ID") and not args.local:
        raise RuntimeError("Workers run on OAR compute nodes; use --local only for validation")
    if args.local and args.mode != "validation":
        raise RuntimeError("--local permits validation only")
    RUNS.mkdir(parents=True, exist_ok=True)
    snapshot = check_snapshot()
    prebuilt = json.loads((ROOT / MANIFEST).read_text()).get("prebuilt")
    if prebuilt and (platform.system() != "Linux" or platform.machine() != prebuilt["architecture"]):
        raise RuntimeError("This binary package needs Linux " + prebuilt["architecture"])
    env = dict(os.environ)
    env.update({"JOBS": str(args.cores), "THREADS": "1", "CHUNK": str(args.chunk),
                "PYTHON": sys.executable, "SELFTEST": "quick", "EXTRA": "",
                "CARGO_BUILD_JOBS": str(args.cores),
                "PYTHONPATH": str(ROOT / "scripts"), "OUT": str(RUNS / "fixtures")})
    if prebuilt:
        env.update({"PREBUILT": "1", "LASSO": str(ROOT / PREBUILT_PATHS["lasso_check"])})
    if args.mode != "validation":
        validated = json.loads((RUNS / "validation-passed.json").read_text())
        if validated["snapshot"] != snapshot:
            raise RuntimeError("The validation marker belongs to another source snapshot")
    with (RUNS / (args.mode + ".lock")).open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        status = RUNS / (args.mode + "-status.json")
        state = {"mode": args.mode, "snapshot": snapshot, "job_id": os.environ.get("OAR_JOB_ID"),
                 "cores": args.cores, "shards": args.shards, "chunk": args.chunk, "state": "running"}
        atomic_json(status, state)
        signal.signal(signal.SIGTERM, lambda *_: (_ for _ in ()).throw(InterruptedError("OAR stopped the job")))
        try:
            if args.mode == "validation":
                marker = RUNS / "validation-passed.json"
                marker.unlink(missing_ok=True)
                if prebuilt:
                    run_logged("binary-smoke", [str(BIN), "jobs"], env)
                else:
                    run_logged("build", ["rustc", "-O", "-o", str(BIN),
                                          "campaign-settle/campaign_settle.rs"], env)
                run_logged("selftest", [str(BIN), "selftest"], env)
                run_logged("fixtures", ["sh", str(DRIVER), "fixtures"], env)
                run_logged("cover-selftest", ["sh", str(DRIVER), "cover", "--selftest",
                                               "--threads", str(args.cores)], env)
                for job in ("n3-rule", "n3-rule-atomic"):
                    out = RUNS / "controls" / job
                    out.mkdir(parents=True, exist_ok=True)
                    run_logged("control-" + job, ["sh", str(DRIVER), "run", job, "1", str(out)], env)
                # Build and test the separate refuter before relying on disjointness.
                if prebuilt:
                    run_logged("lasso-tests", [str(ROOT / PREBUILT_PATHS["lasso_check_tests"]),
                                                "--test-threads", str(args.cores)], env)
                else:
                    run_logged("lasso-build", ["cargo", "build", "--locked", "--release", "--bin", "lasso_check"], env)
                    run_logged("lasso-tests", ["cargo", "test", "--locked", "--release", "--bin", "lasso_check"], env)
                env["OUT"] = str(RUNS / "disjoint")
                run_logged("disjoint", ["sh", str(DRIVER), "disjoint", "100000", "1"], env)
                atomic_json(marker, {"snapshot": snapshot, "job_id": state["job_id"]})
            elif args.mode == "census":
                jobs = ["n3-rule", "n3-rule-atomic", "n2-classl", "n2-atomic", "n2-atomic-all",
                        "n4-opp-regular", "n3-exhaustive", "n4-free-regular"]
                for job in jobs:
                    if job == "n4-free-regular":
                        previous = RUNS / "census" / "n4-opp-regular" / "YES-n4-opp-regular.txt"
                        with previous.open() as stream:
                            gained = any("GAINED" in line.split() for line in stream)
                        if not gained:
                            print("Skipping n4-free-regular: audited n4-opp-regular has GAINED=0", flush=True)
                            continue
                    out = RUNS / "census" / job
                    out.mkdir(parents=True, exist_ok=True)
                    run_logged("probe-" + job, [str(BIN), "probe", job, "--samples", "10000"], env)
                    run_logged("census-" + job, ["sh", str(DRIVER), "run", job,
                                                str(args.shards), str(out)], env)
                    safe = run_logged("resafe-" + job, ["sh", str(DRIVER), "resafe", job, str(out)], env)
                    safe_text = safe.read_text().split("\nSTART ")[-1]
                    counts = re.search(r"PASS (\d+)\s+UNCERTIFIED (\d+)", safe_text)
                    with (out / ("YES-" + job + ".txt")).open() as stream:
                        codes = {line.split()[-1] for line in stream if "RIGID" in line}
                    if not counts or int(counts[1]) != 0 or int(counts[2]) != len(codes):
                        raise RuntimeError("Safe-light control failed or lost members; see " + str(safe))
                print("Five-colour control is excluded pending provenance resolution; see campaign-settle/README.md §5.2.")
            elif args.mode == "cover":
                out = RUNS / "cover"
                out.mkdir(parents=True, exist_ok=True)
                common = ["--threads", str(args.cores), "--out", str(out), "--shard", "0/1"]
                # How the sweep is cut into units, and which apart parts it is
                # about.  Sweep, audit and certs must be given the same ones,
                # and so must every later job of this deployment: the first
                # cover job writes them down and a resubmission reads them back,
                # so that it needs no options and cannot be given other ones.
                options = cover_options(args)
                recorded = RUNS / "cover-options.json"
                if recorded.is_file():
                    first = json.loads(recorded.read_text())
                    if options and options != first:
                        raise RuntimeError("This deployment's cover sweep was started with '" +
                                           shlex.join(first) + "'; resubmit with those options or none")
                    options = first
                else:
                    atomic_json(recorded, options)
                state["cover_options"] = options
                for flag, name in (("--cover-split", "--split"), ("--cover-only", "--only")):
                    if flag in options:
                        common += [name, options[options.index(flag) + 1]]
                run_logged("cover-selftest", ["sh", str(DRIVER), "cover", "--selftest",
                                               "--threads", str(args.cores)], env)
                # Phase 0's 12.8M-state final searches use about 3.5 GB per
                # thread; keep headroom on a partially allocated 128 GB node.
                phase0 = ["--threads", str(min(args.cores, 4)), "--out", str(out), "--shard", "0/1"]
                run_logged("cover-phase0", ["sh", str(DRIVER), "cover", "phase0"] + phase0, env)
                run_logged("cover-census", [str(BIN), "cover", "census", "--threads", str(args.cores),
                                             "--nparts", "537", "--bench-n", "200"], env)
                run_logged("cover-sweep", ["sh", str(DRIVER), "cover", "sweep"] + common, env)
                audit = run_logged("cover-audit", [str(BIN), "cover", "audit"] + common, env)
                # The embedded cover audit currently exits zero on INCOMPLETE.
                # Require its explicit accounting verdict as well as exit status.
                if "SPACE EXHAUSTED:" not in audit.read_text().split("\nSTART ")[-1]:
                    raise RuntimeError("Cover is INCOMPLETE; resume with the same source and configuration")
                certs = out / "certificates.json"
                with certs.open("w") as stream:
                    subprocess.run([str(BIN), "cover", "certs"] + common, cwd=ROOT,
                                   env=env, stdout=stream, check=True)
                if json.loads(certs.read_text()):
                    run_logged("cover-certificates", [sys.executable, "scripts/check_certificate_n.py",
                                                       str(certs), "--light", "regular"], env)
                else:
                    print("No sampled certificates were emitted; external replay has no population.")
            state["state"] = "complete"
        except BaseException as error:
            state.update({"state": "failed", "error": str(error)})
            raise
        finally:
            atomic_json(status, state)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    deploy_parser = sub.add_parser("deploy", help="upload a fresh source snapshot, including untracked sources")
    deploy_parser.add_argument("--host", default="hpc")
    deploy_parser.add_argument("--remote-root", default="lip6-runs")
    deploy_parser.add_argument("--prebuilt", help="directory containing the verified Linux executable bundle")
    package_parser = sub.add_parser("package", help="create an offline archive without connecting to the cluster")
    package_parser.add_argument("--prebuilt", required=True)
    package_parser.add_argument("--output", required=True)
    submit_parser = sub.add_parser("submit", help="submit batch jobs on the login node")
    submit_parser.add_argument("mode", choices=["validation", "census", "cover", "all", "remaining"])
    submit_parser.add_argument("--host", default="hpc")
    submit_parser.add_argument("--run-dir", required=True)
    submit_parser.add_argument("--cores", type=int, default=24)
    submit_parser.add_argument("--cover-cores", type=int, default=12)
    submit_parser.add_argument("--shards", type=int, default=96)
    submit_parser.add_argument("--chunk", type=int, default=4096)
    submit_parser.add_argument("--walltime", default="1000:00:00")
    submit_parser.add_argument("--property", default="host like 'big%'")
    submit_parser.add_argument("--after", help="wait for an existing validation job")
    submit_parser.add_argument("--with-validation", action="store_true",
                               help="queue fresh validation before a single census or cover job")
    cover_split_help = ("cover: cut every apart part into 9^D units, each its own record, so that "
                        "a killed job resumes at a unit (0 = one record per apart part)")
    cover_only_help = "cover: sweep only these apart parts, e.g. 77,278,400"
    submit_parser.add_argument("--cover-split", type=int, default=0, metavar="D", help=cover_split_help)
    submit_parser.add_argument("--cover-only", default="", metavar="LIST", help=cover_only_help)
    status_parser = sub.add_parser("status", help="show scheduler jobs and worker status")
    status_parser.add_argument("--host", default="hpc")
    status_parser.add_argument("--run-dir", required=True)
    for remote_parser in (deploy_parser, submit_parser, status_parser):
        remote_parser.add_argument("--interactive", action="store_true",
                                   help="allow SSH password/key prompts in your own terminal, including at the gateway")
    worker_parser = sub.add_parser("worker", help="internal compute-node entrypoint")
    worker_parser.add_argument("mode", choices=["validation", "census", "cover"])
    worker_parser.add_argument("--cores", type=int, required=True)
    worker_parser.add_argument("--shards", type=int, default=96)
    worker_parser.add_argument("--chunk", type=int, default=4096)
    worker_parser.add_argument("--local", action="store_true")
    worker_parser.add_argument("--cover-split", type=int, default=0, metavar="D", help=cover_split_help)
    worker_parser.add_argument("--cover-only", default="", metavar="LIST", help=cover_only_help)
    args = parser.parse_args()
    if args.command == "submit" and args.mode == "remaining" and not args.after:
        parser.error("submit remaining requires --after <validation-job-id>")
    if hasattr(args, "after") and args.after and not re.fullmatch(r"[1-9][0-9]*", args.after):
        parser.error("after must be a positive OAR job ID")
    for name in ("cores", "cover_cores", "shards", "chunk"):
        if hasattr(args, name) and getattr(args, name) < 1:
            parser.error(name + " must be positive")
    if hasattr(args, "cover_split") and not 0 <= args.cover_split <= 6:
        parser.error("cover-split is 0..6")
    if getattr(args, "cover_only", "") and not re.fullmatch(r"[0-9]+(,[0-9]+)*", args.cover_only):
        parser.error("cover-only is a comma-separated list of apart part numbers")
    if hasattr(args, "walltime") and not re.fullmatch(r"[0-9]+:[0-5][0-9]:[0-5][0-9]", args.walltime):
        parser.error("walltime must be H:MM:SS")
    if hasattr(args, "host") and (args.host.startswith("-") or not re.fullmatch(r"[A-Za-z0-9_.@-]+", args.host)):
        parser.error("invalid SSH host")
    {"deploy": deploy, "package": package, "submit": submit, "status": status, "worker": worker}[args.command](args)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        if error.stdout:
            print(error.stdout, end="" if error.stdout.endswith("\n") else "\n", file=sys.stderr)
        if error.stderr:
            print(error.stderr, end="" if error.stderr.endswith("\n") else "\n", file=sys.stderr)
        raise SystemExit(f"Command failed (exit {error.returncode}); see the output above.")
    except RuntimeError as error:
        raise SystemExit(str(error))
