#!/usr/bin/env python3
"""Build static Linux/x86_64 campaign executables in an isolated Docker worktree."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('lip6_campaign', ROOT / 'scripts/lip6_campaign.py')
campaign = importlib.util.module_from_spec(spec)
spec.loader.exec_module(campaign)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', default='cluster/runs/linux-x86_64')
    parser.add_argument('--image', default='rust:1.95.0-alpine')
    args = parser.parse_args()
    output = Path(args.output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    work_parent = ROOT / 'cluster/runs'
    work_parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='linux-build-', dir=work_parent))
    files = campaign.source_files()
    for source in files:
        destination = work / source.relative_to(ROOT)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, destination)
    sources = {str(path.relative_to(ROOT)): campaign.digest(work / path.relative_to(ROOT)) for path in files
               if path.suffix in {'.rs', '.pml'} or path.name in {'Cargo.toml', 'Cargo.lock'}}
    print('Isolated Linux build directory: ' + str(work), flush=True)
    log = output / 'build.log'
    command = ['docker', 'run', '--rm', '--platform', 'linux/amd64',
               '--mount', 'type=bind,source=' + str(work) + ',target=/work',
               '-w', '/work', args.image, 'sh', 'cluster/linux-build-inside.sh']
    print('Building; output is saved to ' + str(log), flush=True)
    with log.open('w') as stream:
        subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, check=True)
    binaries = {}
    for name in campaign.PREBUILT_PATHS:
        shutil.copy2(work / 'offline-bin' / name, output / name)
        binaries[name] = campaign.digest(output / name)
    image = json.loads(subprocess.check_output(['docker', 'image', 'inspect', args.image], text=True))[0]
    manifest = {'target': 'x86_64-unknown-linux-musl', 'architecture': 'x86_64',
                'image': args.image, 'image_id': image['Id'],
                'rustc': (work / 'offline-bin/rustc-version.txt').read_text(),
                'sources': sources, 'binaries': binaries}
    campaign.atomic_json(output / 'offline-bundle.json', manifest)
    print('Verified static executables: ' + str(output))
    print('Package: python3 scripts/lip6_campaign.py package --prebuilt ' + str(output) +
          ' --output cluster/runs/synth-light-linux-x86_64.tar.gz')


if __name__ == '__main__':
    main()
