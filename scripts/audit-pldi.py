#!/usr/bin/env python3
"""Run PLDI verification sequentially with hard limits and inspect diagnostics."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3,) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (20, 20))
    resource.setrlimit(resource.RLIMIT_FSIZE, (16 * 1024**2,) * 2)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.nice(10)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', nargs='*', type=Path)
    parser.add_argument('--binary', type=Path, help='Existing simqasm executable')
    parser.add_argument('--output', type=Path, default=Path('/tmp/pldi-verification'))
    args = parser.parse_args()
    if args.binary:
        binary = args.binary.resolve()
    else:
        binaries = list((ROOT / 'dist-newstyle/build').glob(
            '*/ghc-*/Feynman-*/x/simqasm/build/simqasm/simqasm'))
        if len(binaries) != 1:
            parser.error('Specify --binary, or build exe:simqasm first')
        binary = binaries[0]
    files = args.files or sorted((ROOT / 'benchmarks/pldi').glob('*.qasm'))
    args.output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env.pop('GHCRTS', None)
    results = []
    for number, path in enumerate(files):
        path = path.resolve()
        expected = len(re.findall(r'^\s*@post\b', path.read_text(), re.M))
        log_path = args.output / f'{number:02d}-{path.stem}.log'
        started = time.monotonic()
        with log_path.open('w') as log:
            try:
                proc = subprocess.run([str(binary), str(path)], cwd=ROOT, env=env,
                                      stdout=log, stderr=subprocess.STDOUT,
                                      preexec_fn=limits, timeout=25)
                code = proc.returncode
            except subprocess.TimeoutExpired:
                code = 'timeout'
        text = log_path.read_text(errors='replace')
        successes = len(re.findall(r'^  Success\b', text, re.M))
        failed = re.findall(r'^Verifying ([^\n]+)\.\.\.\n\s+Failed\b', text, re.M)
        errors = [line[:400] for line in text.splitlines() if re.search(
            r'simqasm:|Type error|Parse error|Error at|ERROR', line)]
        status = 'PASS' if code == 0 and successes == expected and not errors and not failed else 'FAIL'
        if code in ('timeout', -9, -24):
            status = 'LIMIT'
        results.append(dict(file=str(path), status=status, expected=expected,
                            successes=successes, failed=failed, errors=errors,
                            exit=code, seconds=round(time.monotonic()-started, 3),
                            sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                            log=str(log_path)))
        report = dict(binary=str(binary),
                      binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                      results=results)
        (args.output / 'results.json').write_text(json.dumps(report, indent=2)+'\n')
        print(f'{path.name}: {status} ({successes}/{expected})', flush=True)
    return int(any(result['status'] != 'PASS' for result in results))


if __name__ == '__main__':
    raise SystemExit(main())
