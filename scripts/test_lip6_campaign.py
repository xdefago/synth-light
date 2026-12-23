"""Regression tests for partial OAR submissions; no SSH connections or jobs."""
import argparse
from contextlib import redirect_stderr, redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("lip6_campaign", Path(__file__).with_name("lip6_campaign.py"))
campaign = importlib.util.module_from_spec(spec)
spec.loader.exec_module(campaign)


class SubmissionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.runs = Path(self.temp.name)
        patcher = patch.object(campaign, "RUNS", self.runs)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.args = argparse.Namespace(mode="all", host="hpc", run_dir="lip6-runs/test",
                                       after=None, cores=24, cover_cores=12, shards=96,
                                       chunk=4096, walltime="1000:00:00",
                                       property="host like 'big%'", interactive=True)
        self.stdout = io.StringIO()
        self.stderr = io.StringIO()

    def result(self, job=None, code=0, error=""):
        output = "[ADMISSION RULE] Modify resource description with type constraints\n"
        if job:
            output += "OAR_JOB_ID=" + job + "\n"
        return subprocess.CompletedProcess([], code, output, error)

    def submit(self, results):
        with patch.object(campaign, "ssh", side_effect=results) as ssh:
            with redirect_stdout(self.stdout), redirect_stderr(self.stderr):
                campaign.submit(self.args)
            return ssh

    def partial_submission(self):
        with self.assertRaisesRegex(RuntimeError, "census submission failed"):
            self.submit([self.result("1410740"), self.result(code=255, error="walltime rejected\n")])
        return json.loads((self.runs / "submission-1410740.json").read_text())

    def test_failure_displays_remote_error_and_preserves_accepted_validation(self):
        record = self.partial_submission()
        self.assertIn("walltime rejected", self.stderr.getvalue())
        self.assertIn("OAR_JOB_ID=1410740", self.stdout.getvalue())
        self.assertEqual(record["jobs"][0]["job_id"], "1410740")
        self.assertEqual(record["pending_modes"], ["census", "cover"])
        self.assertEqual(record["submission_status"], "partial")

    def test_remaining_submits_only_missing_modes_with_existing_dependency(self):
        self.partial_submission()
        self.args.mode = "remaining"
        self.args.after = "1410740"
        ssh = self.submit([self.result("1410741"), self.result("1410742")])
        self.assertEqual(ssh.call_count, 2)
        for call in ssh.call_args_list:
            self.assertNotIn("-n synth-validation", call.args[1])
            self.assertIn("-a 1410740", call.args[1])
            self.assertFalse(call.kwargs["check"])
        record = json.loads((self.runs / "submission-1410740.json").read_text())
        self.assertEqual([job["mode"] for job in record["jobs"]], ["validation", "census", "cover"])
        self.assertEqual(record["pending_modes"], [])
        self.assertEqual(record["submission_status"], "complete")
        self.assertEqual(self.submit([]).call_count, 0)

    def test_job_id_received_before_connection_failure_is_preserved(self):
        with self.assertRaisesRegex(RuntimeError, "census submission failed"):
            self.submit([self.result("1410740"), self.result("1410741", 255, "connection lost\n")])
        record = json.loads((self.runs / "submission-1410740.json").read_text())
        self.assertEqual([job["job_id"] for job in record["jobs"]], ["1410740", "1410741"])
        self.assertEqual(record["pending_modes"], ["cover"])
        self.args.mode = "remaining"
        self.args.after = "1410740"
        ssh = self.submit([self.result("1410742")])
        self.assertEqual(ssh.call_count, 1)
        self.assertIn("-n synth-cover", ssh.call_args.args[1])

    def test_missing_job_id_is_not_reported_as_success(self):
        with self.assertRaisesRegex(RuntimeError, "validation submission failed"):
            self.submit([self.result()])
        self.assertEqual(list(self.runs.glob("submission-*.json")), [])

    def test_all_with_after_also_reuses_existing_validation(self):
        self.partial_submission()
        self.args.after = "1410740"
        ssh = self.submit([self.result("1410741"), self.result("1410742")])
        self.assertEqual(ssh.call_count, 2)
        self.assertNotIn("-n synth-validation", ssh.call_args_list[0].args[1])

    def test_cover_with_validation_queues_two_jobs_and_no_census(self):
        self.args.mode = "cover"
        self.args.with_validation = True
        ssh = self.submit([self.result("1410800"), self.result("1410801")])
        self.assertEqual(ssh.call_count, 2)
        self.assertIn("-n synth-validation", ssh.call_args_list[0].args[1])
        self.assertIn("-n synth-cover", ssh.call_args_list[1].args[1])
        self.assertIn("-a 1410800", ssh.call_args_list[1].args[1])
        record = json.loads((self.runs / "submission-1410800.json").read_text())
        self.assertEqual([job["mode"] for job in record["jobs"]], ["validation", "cover"])

    def test_cover_split_and_part_list_reach_the_worker_and_the_record(self):
        self.args.mode = "cover"
        self.args.with_validation = True
        self.args.cover_split = 5
        self.args.cover_only = "77,278,400"
        ssh = self.submit([self.result("1410800"), self.result("1410801")])
        self.assertNotIn("--cover-split", ssh.call_args_list[0].args[1])
        self.assertIn("--cover-split 5 --cover-only 77,278,400", ssh.call_args_list[1].args[1])
        record = json.loads((self.runs / "submission-1410800.json").read_text())
        self.assertEqual(record["jobs"][1]["cover_options"],
                         ["--cover-split", "5", "--cover-only", "77,278,400"])
        self.assertNotIn("cover_options", record["jobs"][0])

    def test_new_validation_cannot_be_combined_with_an_old_dependency(self):
        self.args.mode = "cover"
        self.args.with_validation = True
        self.args.after = "1410743"
        with self.assertRaisesRegex(RuntimeError, "without --after"):
            self.submit([])

    def test_resuming_partial_cover_only_submission_does_not_add_census(self):
        self.args.mode = "cover"
        self.args.with_validation = True
        with self.assertRaisesRegex(RuntimeError, "cover submission failed"):
            self.submit([self.result("1410800"), self.result(code=255)])
        self.args.mode = "remaining"
        self.args.with_validation = False
        self.args.after = "1410800"
        ssh = self.submit([self.result("1410801")])
        self.assertEqual(ssh.call_count, 1)
        self.assertIn("-n synth-cover", ssh.call_args.args[1])
        self.assertEqual(self.submit([]).call_count, 0)

    def test_ssh_check_false_returns_failure_output_for_submission_to_record(self):
        with patch.object(campaign.subprocess, "check_output", return_value="proxyjump lip6\n"):
            with patch.object(campaign.subprocess, "run", return_value=self.result(code=255)) as run:
                result = campaign.ssh("hpc", "oarsub ...", interactive=True, check=False,
                                      capture_output=True, text=True)
        self.assertEqual(result.returncode, 255)
        self.assertFalse(run.call_args.kwargs["check"])
        self.assertIn("BatchMode=no", run.call_args.args[0])


class OfflinePackageTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / 'source'
        self.bundle = Path(self.temp.name) / 'bundle'
        self.root.mkdir()
        self.bundle.mkdir()
        for name in ('Cargo.toml', 'Cargo.lock', 'README.md', 'INSTALL.md',
                     'campaign-settle/campaign_settle.rs', 'src/bin/lasso_check.rs'):
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text('source for ' + name)
        sources = {name: campaign.digest(self.root / name) for name in
                   ('Cargo.toml', 'Cargo.lock', 'campaign-settle/campaign_settle.rs', 'src/bin/lasso_check.rs')}
        binaries = {}
        for name in campaign.PREBUILT_PATHS:
            path = self.bundle / name
            path.write_bytes(b'Linux ELF test fixture ' + name.encode())
            path.chmod(0o755)
            binaries[name] = campaign.digest(path)
        (self.bundle / 'offline-bundle.json').write_text(json.dumps({
            'sources': sources, 'binaries': binaries, 'target': 'x86_64-unknown-linux-musl',
            'architecture': 'x86_64', 'rustc': 'test compiler'}))
        for attribute, value in [('ROOT', self.root), ('RUNS', self.root / 'cluster/runs'),
                                 ('BIN', self.root / campaign.PREBUILT_PATHS['campaign_settle']),
                                 ('DRIVER', self.root / 'campaign-settle/run.sh')]:
            patcher = patch.object(campaign, attribute, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def archive(self):
        archive = Path(self.temp.name) / 'offline.tar.gz'
        with patch.object(campaign.subprocess, 'check_output', return_value='test-commit\n'):
            campaign.make_archive(archive, self.bundle)
        return archive

    def test_archive_includes_executable_hashes_and_all_three_linux_binaries(self):
        with tarfile.open(self.archive()) as tar:
            manifest = json.load(tar.extractfile(campaign.MANIFEST))
            self.assertEqual(manifest['prebuilt']['architecture'], 'x86_64')
            for name, destination in campaign.PREBUILT_PATHS.items():
                self.assertEqual(tar.extractfile(destination).read(), (self.bundle / name).read_bytes())
                self.assertEqual(manifest['files'][destination], campaign.digest(self.bundle / name))
                self.assertTrue(tar.getmember(destination).mode & 0o111)

    def test_package_refuses_binary_tampering(self):
        (self.bundle / 'lasso_check').write_bytes(b'changed executable')
        with self.assertRaisesRegex(RuntimeError, 'Prebuilt binary changed'):
            self.archive()

    def test_package_refuses_binaries_from_other_source(self):
        (self.root / 'src/bin/lasso_check.rs').write_text('edited since compilation')
        with self.assertRaisesRegex(RuntimeError, 'Prebuilt binaries have different source'):
            self.archive()

    def test_offline_validation_invokes_test_executable_and_never_rust_or_cargo(self):
        with tarfile.open(self.archive()) as tar:
            tar.extractall(self.root, filter='data')
        stages = []
        def log(name, argv, env, cwd=None):
            stages.append((name, argv, env.copy()))
            return self.root / (name + '.log')
        args = argparse.Namespace(local=True, mode='validation', cores=2, shards=96, chunk=4096)
        with patch.object(campaign.platform, 'system', return_value='Linux'), \
             patch.object(campaign.platform, 'machine', return_value='x86_64'), \
             patch.object(campaign.signal, 'signal'), patch.object(campaign, 'run_logged', side_effect=log):
            campaign.worker(args)
        self.assertFalse(any(argv[0] in ('rustc', 'cargo') for _, argv, _ in stages))
        tests = next(argv for name, argv, _ in stages if name == 'lasso-tests')
        self.assertEqual(tests[0], str(self.root / campaign.PREBUILT_PATHS['lasso_check_tests']))
        self.assertTrue(all(env['PREBUILT'] == '1' for _, _, env in stages))
        self.assertTrue((self.root / 'cluster/runs/validation-passed.json').exists())
        cover_gate = next(argv for name, argv, _ in stages if name == 'cover-selftest')
        self.assertEqual(cover_gate[:4], ['sh', str(campaign.DRIVER), 'cover', '--selftest'])


    def test_cover_worker_gives_sweep_audit_and_certs_the_same_split_and_parts(self):
        with tarfile.open(self.archive()) as tar:
            tar.extractall(self.root, filter='data')
        runs = self.root / 'cluster/runs'
        runs.mkdir(parents=True, exist_ok=True)
        snapshot = campaign.digest(self.root / campaign.MANIFEST)
        (runs / 'validation-passed.json').write_text(json.dumps({'snapshot': snapshot, 'job_id': '1'}))
        stages = []
        def log(name, argv, env, cwd=None):
            stages.append((name, [str(a) for a in argv]))
            path = self.root / (name + '.log')
            path.write_text('\nSTART now\nSPACE EXHAUSTED: every filling\n')
            return path
        certs = []
        def run(argv, **kwargs):
            certs.append([str(a) for a in argv])
            kwargs['stdout'].write('[]')
            return subprocess.CompletedProcess(argv, 0)
        def work(cores, split, only):
            del stages[:], certs[:]
            args = argparse.Namespace(local=False, mode='cover', cores=cores, shards=96, chunk=4096,
                                      cover_split=split, cover_only=only)
            with patch.object(campaign.platform, 'system', return_value='Linux'), \
                 patch.object(campaign.platform, 'machine', return_value='x86_64'), \
                 patch.dict(campaign.os.environ, {'OAR_JOB_ID': '1500000'}), \
                 patch.object(campaign.signal, 'signal'), \
                 patch.object(campaign, 'run_logged', side_effect=log), \
                 patch.object(campaign.subprocess, 'run', side_effect=run), redirect_stdout(io.StringIO()):
                campaign.worker(args)
        def check(cores):
            tail = ['--threads', str(cores), '--out', str(runs / 'cover'), '--shard', '0/1',
                    '--split', '5', '--only', '77,278,400']
            sweep = next(argv for name, argv in stages if name == 'cover-sweep')
            audit = next(argv for name, argv in stages if name == 'cover-audit')
            self.assertEqual(sweep[-len(tail):], tail)
            self.assertEqual(audit[-len(tail):], tail)
            self.assertEqual(certs[0][-len(tail):], tail)
            status = json.loads((runs / 'cover-status.json').read_text())
            self.assertEqual(status['state'], 'complete')
            self.assertEqual(status['cover_options'], ['--cover-split', '5', '--cover-only', '77,278,400'])
        work(32, 5, '77,278,400')
        check(32)
        # A resubmission with no options, and another core count, sweeps as the first job did.
        work(24, 0, '')
        check(24)
        # One with other options is stopped before it reaches the checker.
        with self.assertRaisesRegex(RuntimeError, "started with '--cover-split 5 --cover-only 77,278,400'"):
            work(24, 4, '77,278,400')
        self.assertEqual(stages, [])
        status = json.loads((runs / 'cover-status.json').read_text())
        self.assertEqual(status['state'], 'failed')


class CoverDriverTests(unittest.TestCase):
    """Exercise the real shell driver from the repository root, as OAR does.

    The stand-in checker rejects unsupported modes and unreadable data files;
    mathematical controls are tested separately with the actual Linux binary.
    """
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.driver = self.root / 'campaign-settle/run.sh'
        self.driver.parent.mkdir()
        shutil.copyfile(campaign.DRIVER, self.driver)
        data = self.root / 'campaign-cover'
        data.mkdir()
        for name in ('residue-3col-regular.txt', 'certified-3col-regular.txt'):
            shutil.copyfile(campaign.ROOT / 'campaign-cover' / name, data / name)
        proof = self.root / 'proof'
        proof.mkdir()
        for name in ('nonrigid_short_far_witness', 'nonrigid_ranking_counterexample',
                     'nonrigid_rank_differential', 'hull_invariant_check', 'nonrigid_rank_check'):
            (proof / (name + '.py')).write_text('print("fixture replay stand-in")\n')
        self.calls = self.root / 'calls.jsonl'
        checker = self.driver.with_name('campaign_settle')
        checker.write_text('#!' + sys.executable + '\n' + '''import json, os, sys
from pathlib import Path
args = sys.argv[1:]
if args[0] == 'cover':
    if any(x in args for x in ('--phase0', '--sweep', '--probe')):
        sys.exit(2)
    for flag in ('--residue', '--certified'):
        indices = [i for i, value in enumerate(args) if value == flag]
        if not indices or not Path(args[indices[-1] + 1]).read_text().strip():
            sys.exit(1)
with open(os.environ['COVER_TEST_CALLS'], 'a') as stream:
    stream.write(json.dumps(args) + '\\n')
if os.environ.get('COVER_TEST_FAIL_GATE') and '--selftest' in args:
    sys.exit(1)
''')
        checker.chmod(0o755)
        self.env = dict(os.environ, PREBUILT='1', JOBS='2', PYTHON=sys.executable,
                        OUT=str(self.root / 'out'), COVER_TEST_CALLS=str(self.calls))

    def run_driver(self, *args):
        return subprocess.run(['sh', str(self.driver), 'cover', *args], cwd=self.root,
                              env=self.env, capture_output=True, text=True)

    def test_bare_and_documented_dashed_modes_reach_the_checker_after_gates(self):
        for mode in ('phase0', '--phase0', 'sweep', '--sweep'):
            with self.subTest(mode=mode):
                self.calls.unlink(missing_ok=True)
                result = self.run_driver(mode, '--threads', '2')
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                calls = [json.loads(line) for line in self.calls.read_text().splitlines()]
                self.assertEqual(calls[0], ['selftest'])
                self.assertIn('--selftest', calls[1])
                self.assertIn(mode.lstrip('-'), calls[2])
                self.assertEqual(len(calls), 3)

    def test_failed_cover_gate_prevents_phase0(self):
        self.env['COVER_TEST_FAIL_GATE'] = '1'
        result = self.run_driver('phase0')
        self.assertEqual(result.returncode, 1)
        self.assertIn('COVER SELF-TEST FAILED', result.stderr)
        calls = [json.loads(line) for line in self.calls.read_text().splitlines()]
        self.assertEqual(len(calls), 2)

    def test_cover_selftest_uses_the_same_data_paths_as_campaign(self):
        result = self.run_driver('--selftest', '--threads', '2')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        calls = [json.loads(line) for line in self.calls.read_text().splitlines()]
        self.assertEqual(len(calls), 1)
        self.assertIn('--selftest', calls[0])


if __name__ == "__main__":
    unittest.main()
