#!/usr/bin/env python3
"""Check the exact local Lean import closure and optionally export a clean project.

Run inside the Lean project, with no third-party Python dependencies.
"""
import argparse
import hashlib
from pathlib import Path
import re
import shutil

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "A002956"
IMPORT = re.compile(r"^import[ \t]+([A-Za-z0-9_.]+)", re.M)
META = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "AuditCore.lean",
        "Audit.lean", "VERIFY.md", "core_sources.py", "A002956/Lindemann/LICENSE"]


def closure(root):
    pending, found = [root], set()
    while pending:
        name = pending.pop()
        if name in found:
            continue
        found.add(name)
        source = ROOT / (name.replace(".", "/") + ".lean")
        if not source.is_file():
            raise SystemExit("Missing project import " + str(source))
        pending.extend(m for m in IMPORT.findall(source.read_text(encoding="utf-8"))
                       if m == "A002956" or m.startswith("A002956."))
    return {Path(m.replace(".", "/") + ".lean") for m in found}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--export", type=Path, help="create this new directory with the core sources")
    ap.add_argument("--list", action="store_true", help="list the source paths and SHA-256 digests")
    ap.add_argument("--strict", action="store_true", help="fail on additional project modules")
    args = ap.parse_args()
    sources = closure("A002956.Core")
    unused = {p.relative_to(ROOT) for p in SRC.rglob("*.lean")} - sources
    print(f"{len(sources)} reachable modules including A002956.Core, {len(unused)} outside the core")
    if args.strict and unused:
        raise SystemExit("Extra modules in A002956/")
    if closure("A002956") != sources | {Path("A002956.lean")}:
        raise SystemExit("Umbrella and core import closures differ")
    paths = sorted(sources | {Path("A002956.lean")} | {Path(p) for p in META})
    for p in paths:
        if not (ROOT / p).is_file():
            raise SystemExit("Missing file " + str(p))
    if args.list:
        for p in paths:
            print(hashlib.sha256((ROOT / p).read_bytes()).hexdigest(), p.as_posix())
    if args.export is not None:
        args.export.mkdir(parents=True, exist_ok=False)
        for p in paths:
            (args.export / p).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / p, args.export / p)
        print("Wrote", args.export)


if __name__ == "__main__":
    main()
