"""Run under lake env after fetching the pinned mathlib cache. Python >= 3.9."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("-j", type=int, default=3, help="maximum number of simultaneous compilers")
args = parser.parse_args()
if args.j < 1:
    parser.error("-j must be positive")
os.chdir(Path(__file__).resolve().parent)
sources, imports = {}, {}

def visit(name):
    if name in imports:
        return
    path = Path(name.replace(".", "/") + ".lean")
    content = path.read_text(encoding="utf-8")
    sources[name] = path
    deps = re.findall(r"^import\s+([A-Za-z0-9_.]+)", content, re.M)
    imports[name] = {d for d in deps if d != "Mathlib" and not d.startswith(("Mathlib.", "Lean.", "Std.", "Batteries."))}
    for dep in imports[name]:
        visit(dep)

for root in ("BothPapers", "DivisorMinimax", "JointResult", 'ArithmeticResult', 'EvenAll', 'Assemble', 'AdaptiveNorm', 'SharpElementary', 'SharpApplication', 'PolarDeform', 'PolarExpansion', 'Aggregate', 'MeshAggregate', 'PolarLower', 'SmallMesh', 'WideAggregate'):
    visit(root)
if {p.resolve() for p in sources.values()} != {p.resolve() for p in [*Path(".").glob("*.lean"), *Path("A002956").glob("*.lean")] if p.name != "Audit.lean"}:
    raise RuntimeError("The theorem roots do not cover all the packaged sources")
print("Compiling", len(sources), "modules", flush=True)
with tempfile.TemporaryDirectory(prefix="sharp-verify-") as dest:
    env = dict(os.environ)
    env["LEAN_PATH"] = dest + os.pathsep + env.get("LEAN_PATH", "")
    compiler = ["lean", "-j1", "-DElab.async=false"]

    def check(name):
        src = sources[name]
        out = Path(dest) / src.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(compiler + ["-o", str(out), str(src)], check=True, env=env)
        return name

    done, pending, queue = set(), set(), set(sources)
    with ThreadPoolExecutor(args.j) as pool:
        while queue or pending:
            for name in sorted(queue):
                if len(pending) >= args.j:
                    break
                if imports[name] <= done:
                    pending.add(pool.submit(check, name))
                    queue.remove(name)
            if not pending:
                raise RuntimeError("Import cycle " + str(queue))
            ready, pending = wait(pending, return_when=FIRST_COMPLETED)
            for task in ready:
                name = task.result()
                done.add(name)
                print(f"{len(done):3d}/{len(sources)} {name}", flush=True)
    subprocess.run(compiler + ["Audit.lean"], check=True, env=env)

    entries = Path("../verification/Entrypoints.lean")
    if entries.exists():
        subprocess.run(compiler + [str(entries)], check=True, env=env)
