"""Regenerate the large Lean DP certificates in an isolated directory and compare."""
from pathlib import Path
import shutil, tempfile, subprocess, sys
root = Path(__file__).resolve().parent
scripts = ['verify_rows.py','Reps35.py','Reps53.py','ShapeDP.py','ShapeOrbit35.py','TransferOrbit53.py']
with tempfile.TemporaryDirectory() as d:
    tmp = Path(d)
    (tmp/'A002956').mkdir()
    for s in scripts + ['A002956/ProfileRowTable.lean']:
        shutil.copy(root/s, tmp/s)
    for cmd in ['ShapeDP.py 3 4', 'ShapeDP.py 3 5 --compact --split',
                'Reps35.py', 'ShapeOrbit35.py', 'ShapeDP.py 5 3 --compact', 'Reps53.py',
                'TransferOrbit53.py']:
        subprocess.run([sys.executable, *cmd.split()], cwd=tmp, check=True)
    checked = []
    for path in sorted((tmp/'A002956').glob('*.lean')):
        if path.name == 'ProfileRowTable.lean':
            continue
        target = root/'A002956'/path.name
        if not target.exists() or path.read_bytes() != target.read_bytes():
            raise ValueError('Mismatch in '+path.name)
        checked.append(path.name)
    print('Regenerated and matched',len(checked),'Lean modules.')
    print(*checked,sep='\n')
