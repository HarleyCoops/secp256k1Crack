#!/usr/bin/env python3
"""Check the collected Lean sources using existing workspace dependencies."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    base = Path(__file__).resolve().parent
    parser.add_argument("--project", type=Path,
                        default=base.parent / "semaev-last-fall-lean")
    parser.add_argument("--lean", default=shutil.which("lean"))
    args = parser.parse_args()
    if not args.lean:
        parser.error("Lean was not found; supply --lean /path/to/lean")
    project = args.project.resolve()
    packages = project / ".lake/packages"
    if not packages.is_dir():
        parser.error("Existing project dependency cache is missing")
    libraries = [project / ".lake/build/lib/lean"]
    libraries += sorted(p / ".lake/build/lib/lean" for p in packages.iterdir()
                        if (p / ".lake/build/lib/lean").is_dir())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
    subprocess.run([args.lean, "--version"], check=True, env=env, cwd=project)
    failures = []
    for path in sorted((base / "lean").glob("*.lean")):
        print(f"Checking {path.name}", flush=True)
        result = subprocess.run([args.lean, "--stdin"], input=path.read_text(),
                                text=True, cwd=project, env=env)
        if result.returncode:
            failures.append(path.name)
    if failures:
        print("Failed: " + ", ".join(failures), file=sys.stderr)
        return 1
    print("All collected Lean source files passed.")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
