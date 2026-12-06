"""Regenerate the affine symmetry witness and checked certificate for row 3,5.

Run after python ShapeDP.py 3 5 --compact --split in the package root.
All generated data are checked inside Lean.
"""
from pathlib import Path
import ShapeDP
g,b=3,5
def transform(x,u,t):
    return sum(1 << (g*m+(u*c+t*m)%g)
               for m in range(b+1) for c in range(g) if x >> (g*m+c) & 1)
def witness(x):
    return min((transform(x,u,t),u,t) for u in range(1,g) for t in range(g))
p=ShapeDP.gen(g,b)[-1]
data=sorted((x,*witness(x)) for x in p)
assert len(set(t[1] for t in data))==645
# Keep proof assembly compatible with the ledgerFast route.
out=['import A002956.ShapeDP35','import A002956.TransferReps35Data','import A002956.TransferOrbit',
     '', 'namespace A002956.Transfer','','set_option Elab.async false','set_option maxHeartbeats 5000000','set_option maxRecDepth 8192','']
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
tree(data,'wit35')
def proof(a,name):
    if len(a)>64:
        n=len(a)//2
        proof(a[:n],name+'_l')
        proof(a[n+1:],name+'_r')
    out.append(f'theorem orbits_{name} : {name}.check (Orbit.guard 3 5 wit35 rep35) = true := by')
    if len(a)>64:
        out.append(f'  exact Cache.check_node (by decide +kernel) orbits_{name}_l orbits_{name}_r\n')
    else:out.append('  decide +kernel\n')
proof(data,'tree_3_5_15')
out.append('end A002956.Transfer')
Path('A002956/ShapeOrbit35Data.lean').write_text('\n'.join(out)+'\n')
Path('A002956/ShapeDPTerm35.lean').write_text('''import A002956.ShapeOrbit35Data
import A002956.TransferReps35

namespace A002956.Transfer

theorem good_tree_3_5_15 :
    tree_3_5_15.check (Cache.guardBase (ProfileRow.ledgerFast 3 5)) = true := by
  rw [show ProfileRow.ledgerFast 3 5 = ProfileRow.ledgerBits 3 5 from
    funext fun x => ProfileRow.ledgerFast_eq_bits x]
  exact Orbit.check_ok rep35_ok orbits_tree_3_5_15

end A002956.Transfer
''')
