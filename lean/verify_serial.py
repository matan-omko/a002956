"""Recheck all reachable Lean modules sequentially with a small memory footprint.

Run 'lake exe cache get', then 'lake env python3 verify_serial.py' in this
directory. Uses the pinned Lean executable and an isolated project build
directory. Mathlib and its dependencies must already be available.
"""
import os, re, subprocess, sys, tempfile
from pathlib import Path

def main():
    os.chdir(Path(__file__).resolve().parent)
    seen, ordered = set(), []
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        source = Path(name.replace('.', '/') + '.lean')
        for dep in re.findall(r'^import (A002956(?:\.\w+)+)', source.read_text(), re.M):
            visit(dep)
        ordered.append(source)
    visit('A002956')
    assert set(ordered) == set(Path('A002956').rglob('*.lean')) | {Path('A002956.lean')}
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    with tempfile.TemporaryDirectory(prefix='a002956-verify-') as tmp:
        env['LEAN_PATH'] = tmp + os.pathsep + env.get('LEAN_PATH', '')
        lean = ['lean', '-j1', '-DElab.async=false']
        for idx, source in enumerate(ordered, 1):
            out = Path(tmp) / source.with_suffix('.olean')
            out.parent.mkdir(parents=True, exist_ok=True)
            print(f'[{idx}/{len(ordered)}] {source}', flush=True)
            subprocess.run(lean + ['-o',str(out),str(source)],env=env,check=True)
        subprocess.run(lean + ['Audit.lean'],env=env,check=True)
    subprocess.run([sys.executable, 'verify_rows.py'], check=True)

if __name__ == '__main__':
    main()
