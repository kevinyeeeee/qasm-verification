#!/usr/bin/env python3
"""Compare standalone simqasm verdicts with every fixture's expectations."""

from pathlib import Path
import re
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parents[2]
    fixtures = sorted((root / "tests/assertions/programs").glob("*.qasm"))
    failures = 0
    checked = 0
    if not fixtures:
        raise SystemExit("No assertion fixtures found")
    for fixture in fixtures:
        expected = [value == "true" for value in re.findall(
            r"^// expect-assert (true|false) \S+$", fixture.read_text(), re.MULTILINE)]
        try:
            run = subprocess.run(
                ["cabal", "run", "-j1", "simqasm", "--", str(fixture)],
                cwd=root, capture_output=True, text=True, timeout=60)
        except (OSError, subprocess.TimeoutExpired) as error:
            print(f"FAIL {fixture.name}: {error}")
            failures += 1
            continue
        actual = [value == "passed" for value in re.findall(
            r"^Assertion .*: (passed|failed)$", run.stdout, re.MULTILINE)]
        if run.returncode != 0 or not expected or actual != expected:
            print(f"FAIL {fixture.name}: expected {expected}, got {actual}")
            print(run.stdout + run.stderr)
            failures += 1
        else:
            print(f"PASS {fixture.name} ({len(actual)} standalone verdicts)")
            checked += len(actual)
    print(f"{checked} standalone verdicts matched; {failures} fixture failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
