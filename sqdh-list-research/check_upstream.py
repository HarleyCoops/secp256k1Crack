#!/usr/bin/env python3
"""Check the local Bochum source slice with the cached workspace Mathlib.

This compiles proofs only. It does not execute an ECDLP algorithm. Original
4.34.1 sources are preserved separately; this is a local 4.37.0-rc1 port.
Build artifacts and cache records stay in a temporary directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    base = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", default=["ECDLog.VerifyParsimony"])
    parser.add_argument("--project", type=Path, default=base.parent / "semaev-last-fall-lean")
    parser.add_argument("--build", type=Path, default=Path(tempfile.gettempdir()) / "sqdh-bochum-build")
    parser.add_argument("--lean", default="/Users/tux/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean")
    args = parser.parse_args()
    source_root = base / "upstream/bochum-port"
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    cache_path = build / "checks.json"
    cache = json.loads(cache_path.read_text()) if cache_path.exists() else {}
    mathlib = args.project / ".lake/packages/mathlib"
    mathlib_rev = subprocess.run(["git", "rev-parse", "HEAD"], cwd=mathlib,
                                check=True, capture_output=True, text=True).stdout.strip()
    version = subprocess.run([args.lean, "--version"], check=True,
                             capture_output=True, text=True).stdout.strip()
    libraries = [build, args.project / ".lake/build/lib/lean"]
    libraries += sorted(p / ".lake/build/lib/lean" for p in (args.project / ".lake/packages").iterdir()
                        if (p / ".lake/build/lib/lean").is_dir())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
    checked = {}

    def check(module):
        if module in checked:
            return checked[module]
        path = source_root / (module.replace(".", "/") + ".lean")
        data = path.read_bytes()
        deps = re.findall(r"^import (ECDLog[.\w]+)", data.decode(), re.M)
        dep_keys = [check(dep) for dep in deps]
        key = hashlib.sha256(data + json.dumps([version, mathlib_rev, dep_keys]).encode()).hexdigest()
        output = build / (module.replace(".", "/") + ".olean")
        if (cache.get(module, {}).get("key") == key
                and cache[module].get("exit") == 0 and output.exists()):
            print("Cached " + module, flush=True)
            checked[module] = key
            return key
        output.parent.mkdir(parents=True, exist_ok=True)
        print("Checking " + module, flush=True)
        result = subprocess.run([args.lean, "--root=" + str(source_root), "-M8192",
                                 "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                                 "-o", str(output), str(path)], cwd=source_root,
                                env=env, text=True, capture_output=True, timeout=300)
        record = {"key": key, "source_sha256": hashlib.sha256(data).hexdigest(),
                  "lean": version, "mathlib_revision": mathlib_rev,
                  "dependencies": deps, "exit": result.returncode,
                  "output": result.stdout + result.stderr}
        cache[module] = record
        cache_path.write_text(json.dumps(cache, indent=2) + "\n")
        if record["output"]:
            print(record["output"], flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        checked[module] = key
        return key

    for module in args.modules:
        check(module)
    records = {module: cache[module] for module in checked}
    (base / "validation/bochum-port-results.json").write_text(json.dumps(records, indent=2) + "\n")
    print(f"Checked source closure: {len(records)} modules", flush=True)


if __name__ == "__main__":
    main()
