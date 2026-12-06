"""Regenerate the affine symmetry witness and checked certificate for row 5,3.

Run after python ShapeDP.py 5 3 --compact in the package root.
The representative score proofs use the separate TransferReps53 modules.
All generated data are checked inside Lean.
"""
from pathlib import Path
import ShapeDP
g,b=5,3
def transform(x,u,t):
    return sum(1 << (g*m+(u*c+t*m)%g)
               for m in range(b+1) for c in range(g) if x >> (g*m+c) & 1)
def witness(x):
    return min((transform(x,u,t),u,t) for u in range(1,g) for t in range(g))
p=ShapeDP.gen(g,b)[-1]
data=sorted((x,*witness(x)) for x in p)
assert len(set(t[1] for t in data))==253
out=['import A002956.ShapeDP53','import A002956.TransferReps53Data','import A002956.TransferOrbit',
     '', 'namespace A002956.Transfer','','set_option maxHeartbeats 5000000','set_option maxRecDepth 8192','']
def tree(a,name):
    if len(a)<=64:
        s=';'.join(','.join(map(str,q)) for q in a)
        out.append(f'def {name} : Cache := cacheData% "{s}"\n')
    else:
        n=len(a)//2
        tree(a[:n],name+'_l')
        tree(a[n+1:],name+'_r')
        x,y,u,t=a[n]
        out.append(f'def {name} : Cache := .node {x} [{y},{u},{t}] {name}_l {name}_r\n')
tree(data,'wit53')
def proof(a,name):
    if len(a)>64:
        n=len(a)//2
        proof(a[:n],name+'_l')
        proof(a[n+1:],name+'_r')
    out.append(f'theorem orbits_{name} : {name}.check (Orbit.guard 5 3 wit53 rep53) = true := by')
    if len(a)>64:
        out.append(f'  exact Cache.check_node (by decide +kernel) orbits_{name}_l orbits_{name}_r\n')
    else:out.append('  decide +kernel\n')
proof(data,'tree_5_3_15')
out.append('end A002956.Transfer')
Path('A002956/TransferOrbit53Data.lean').write_text('\n'.join(out)+'\n')
Path('A002956/TransferOrbit53.lean').write_text('''import A002956.TransferOrbit53Data
import A002956.TransferReps53

namespace A002956.Transfer

theorem good_tree_5_3_15 :
    tree_5_3_15.check (Cache.guardBase (ProfileRow.ledgerBits 5 3)) = true :=
  Orbit.check_ok rep53_ok orbits_tree_5_3_15

end A002956.Transfer
''')

# Generate ordinary step proofs and isolate their compilation from the
# terminal certificate. The affine proof replaces only the terminal check.
cert = Path(ShapeDP.proofs(g,b))
s = cert.read_text()
i = s.index('theorem good_tree_5_3_15')
j = s.index('theorem good_tree_5_3_14')
k = s.index('theorem checked_5_3')
Path('A002956/ShapeDPSteps53.lean').write_text(
    s[:i]+s[j:k]+'end A002956.Transfer\n')
cert.write_text('import A002956.ShapeDPSteps53\nimport A002956.TransferOrbit53\n\n'
                'namespace A002956.Transfer\n\n'+s[k:])
