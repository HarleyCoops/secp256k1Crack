#!/usr/bin/env python3
"""Materialize the pinned Bochum sources and apply this repository's patches."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def verified_source(path, record, raw_url):
    if path.exists():
        data = path.read_bytes()
    else:
        with urlopen(f"{raw_url}/{record['path']}", timeout=30) as response:
            data = response.read()
    if sha256(data) != record["sha256"] or git_blob(data) != record["git_blob_sha"]:
        raise ValueError(f"Hash mismatch for pinned source {record['path']}")
    return data


def write_if_missing(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"Refusing to overwrite {path}")
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def main():
    root = Path(__file__).resolve().parent
    evidence = json.loads((root / "validation/bochum-parsimony-sources.json").read_text())
    checks = json.loads((root / "validation/bochum-port-results.json").read_text())
    raw_url = f"https://raw.githubusercontent.com/{evidence['repository']}/{evidence['commit']}"
    pinned = root / "upstream/bochum-de03d4b7"
    overlay_paths = {}
    originals = {}

    with tempfile.TemporaryDirectory(prefix="sqdh-bochum-source-") as directory:
        staging = Path(directory)
        for record in evidence["files"]:
            source = Path(record["path"])
            original = pinned / source
            data = verified_source(original, record, raw_url)
            originals[original] = data
            if source.suffix == ".lean":
                module = ".".join(source.relative_to("lean").with_suffix("").parts)
                relative_port = Path("upstream/bochum-port") / source.relative_to("lean")
                candidate = staging / relative_port
                candidate.parent.mkdir(parents=True, exist_ok=True)
                candidate.write_bytes(data)
                overlay_paths[relative_port] = (candidate, module)

        patch = root / "upstream/bochum-port.patch"
        subprocess.run(["git", "apply", "--no-index", "--whitespace=nowarn", str(patch)],
                       cwd=staging, check=True)
        port_data = {}
        for relative, (candidate, module) in overlay_paths.items():
            data = candidate.read_bytes()
            if sha256(data) != checks[module]["source_sha256"]:
                raise ValueError(f"Patched source differs from the checked module {module}")
            port_data[root / relative] = data

        for path, data in (*originals.items(), *port_data.items()):
            write_if_missing(path, data)
    print(f"Verified {len(originals)} pinned sources and {len(overlay_paths)} ported modules.")


if __name__ == "__main__":
    main()
