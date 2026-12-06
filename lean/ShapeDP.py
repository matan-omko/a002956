"""Recreate Lean certificates for a row of the signed-family calculation.

Run in the project root. Requires only Python 3.10+ and verify_rows.py.
    python ShapeDP.py 3 4
    python ShapeDP.py 3 5 --compact --split
    python ShapeOrbit35.py  # substitute the affine orbit check in the last layer

The generated data are untrusted. Cache.guardStep checks transitions and
the complete polynomial recurrence at every internal state. Cache.guardBase
checks all terminal scores against the Lean ledger evaluator. The final
theorem compares the start state with ProfileRow.defectTable.
"""
from itertools import zip_longest
from collections import Counter
from verify_rows import kernels
import argparse, re, ast
def sumPoly(u,v):return tuple(a+b for a,b in zip_longest(u,v,fillvalue=0))
def diff(u,v):return tuple(a-b for a,b in zip_longest(u,v,fillvalue=0))
def gen(g,b):
    mask=(1<<(g*(b+1)))-1
    S=[sum(1<<(j*g+c) for j in range(b+1)) for c in range(g)]
    L=[(j,c) for j in range(1,b+1) for c in range(g)]
    def turn(X,c):return sum(((X&S[r])<<(g+(r-c)%g-r))>>g for r in range(g))
    def step(X,j,c):return X|((turn(X,c)<<(g*j))&mask)
    # X holds bit m*g+d iff (m,-d) is attainable from the positive
    # letters. Each negative multiset and kernel induces a forbidden mask.
    F=Counter()
    K0=kernels(g)
    def neg(start,m,X):
        if m==0:
            for K,n in K0.items():
                U=0
                for c in K: U|=turn(X,-c)
                F[U&~((1<<g)-1)]+=n
            return
        for i in range(start,len(L)):
            w,c=L[i]
            if w>m: break
            neg(i,m-w,step(X,w,-c))
    neg(0,b,1)
    def score(X):return sum(n for U,n in F.items() if not U&X)
    P=[{} for _ in range(len(L)+1)]
    def run(i,X):
        if X in P[i]:return P[i][X]
        T=X
        if i==len(L): ans=(score(X),)
        elif (X>>(g*b))==(1<<g)-1 and b>0:ans=()
        else:
            j,c=L[i]
            ans=prev=run(i+1,X)
            for a in range(1,b//j+1):
                X=step(X,j,c);child=run(i+1,X)
                ans=sumPoly(ans,(0,)*(a*j)+diff(child,prev));prev=child
        P[i][T]=ans
        return ans
    root=run(0,1)
    expect=ast.literal_eval(re.search(r'\| %d, %d => (\[.*\])'%(g,b),open('A002956/ProfileRowTable.lean').read())[1])
    assert list(root)==expect,(g,b,root,expect)
    return P

def leanList(t):
    return '['+','.join(map(str,t))+']'
def generate(g,b,module='A002956.TransferCache',chunk=64,fast=False):
    if fast: module='A002956.ShapeLiteral'
    P=gen(g,b)
    path='A002956/ShapeDP%d%d.lean'%(g,b)
    with open(path,'w') as fh:
        def out(s):print(s,file=fh)
        out('import '+module+'\n\nnamespace A002956.Transfer\n\n/- Independently checked dynamic-programming data, sorted by the attainable-pair mask. -/\n')
        def tree(a,name,level,sub):
            if not a: return '.empty'
            i=len(a)//2
            x,v=a[i]
            split=len(a)>chunk
            if fast and not split and sub:
                values=';'.join(','.join(map(str,(k,*v))) for k,v in a)
                out(f'def {name} : Cache := cacheData% "{values}"\n')
                return name
            l=tree(a[:i],name+'_l',0 if split else level+1,split)
            r=tree(a[i+1:],name+'_r',0 if split else level+1,split)
            pad='\n'+'  '*(level+1)
            body='.node '+str(x)+' '+leanList(v)
            if len(a)>1:body+=pad+l+pad+r
            else:body+=' '+l+' '+r
            if sub:
                out('def '+name+' : Cache :=\n  '+body+'\n')
                return name
            return '('+body+')'
        for i,layer in enumerate(P):
            tree(sorted(layer.items()),'tree_%d_%d_%d'%(g,b,i),1,True)
        out('end A002956.Transfer')
    return path

def proofs(g,b,chunk=64):
    P=gen(g,b)
    path='A002956/ShapeDPCert%d%d.lean'%(g,b)
    with open(path,'w') as fh:
        def out(s):print(s,file=fh)
        out(f'''import A002956.ShapeDP{g}{b}
import A002956.LargePairLedgerBits
import A002956.ProfileRowTable
import A002956.CoefficientBits

namespace A002956.Transfer

set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
''')
        def tree(n,name,guard):
            if n>chunk:
                tree(n//2,name+'_l',guard)
                tree(n-n//2-1,name+'_r',guard)
            out(f'theorem good_{name} : {name}.check ({guard}) = true := by')
            if n>chunk:
                out(f'  exact Cache.check_node (by decide +kernel) good_{name}_l good_{name}_r\n')
            else: out('  decide +kernel\n')
        for i in reversed(range(len(P))):
            guard=f'Cache.guardBase (ProfileRow.ledgerBits {g} {b})' if i==g*b else f'Cache.guardStep {g} {b} {i//g+1} {i%g} tree_{g}_{b}_{i+1}'
            tree(len(P[i]),f'tree_{g}_{b}_{i}',guard)
        out(f'''theorem checked_{g}_{b} :
    packedPoly {g} {b} (ProfileRow.ledgerBits {g} {b}) = ProfileRow.defectTable {g} {b} := by
  have h{g*b} := Cache.base_ok {g} {b} (ProfileRow.ledgerBits {g} {b}) good_tree_{g}_{b}_{g*b}''')
        for i in reversed(range(g*b)):
            out(f'  have h{i} := Cache.step_ok (g:={g}) (b:={b}) (i:=(⟨{i//g},by decide⟩,⟨{i%g},by decide⟩)) h{i+1} good_tree_{g}_{b}_{i}')
        out(f'  exact h0 1 (ProfileRow.defectTable {g} {b}) (by decide +kernel)\n\nend A002956.Transfer')
    return path

def split_edges(g,b):
    path='A002956/ShapeDPCert%d%d.lean'%(g,b)
    s=open(path).read()
    i=s.index('theorem good_')
    j=s.index(f'theorem good_tree_{g}_{b}_{g*b-1}')
    k=s.index(f'theorem checked_{g}_{b}')
    name=f'ShapeDPEdges{g}{b}'
    edge=s[:i].replace('set_option maxHeartbeats','set_option Elab.async false\nset_option maxHeartbeats')+s[j:k]+'end A002956.Transfer\n'
    open('A002956/'+name+'.lean','w').write(edge)
    cert='import A002956.'+name+'\n'+s[:j]+s[k:]
    open(path,'w').write(cert)

def split_terminal(g,b,fast=True):
    path='A002956/ShapeDPCert%d%d.lean'%(g,b)
    s=open(path).read()
    j=s.index(f'theorem checked_{g}_{b}')
    name=f'ShapeDPTerm{g}{b}'
    term=s[:j].replace('import A002956.ShapeDPEdges%d%d\n'%(g,b),'')
    if fast:
        term=term.replace('ProfileRow.ledgerBits','ProfileRow.ledgerFast').replace('A002956.LargePairLedgerBits','A002956.LargePairLedgerFast')
    open('A002956/'+name+'.lean','w').write(term+'end A002956.Transfer\n')
    cert='import A002956.'+name+'\n'+s[:s.index('theorem good_tree_')]+s[j:]
    if fast:
        cert=cert.replace(f'  have h{g*b} := Cache.base_ok {g} {b} (ProfileRow.ledgerBits {g} {b})',f'''  have he : ProfileRow.ledgerFast {g} {b} = ProfileRow.ledgerBits {g} {b} :=
    funext fun x => ProfileRow.ledgerFast_eq_bits x
  rw [← he]
  have h{g*b} := Cache.base_ok {g} {b} (ProfileRow.ledgerFast {g} {b})''')
    open(path,'w').write(cert)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("g", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("--compact", action="store_true",
                    help="use ShapeLiteral for compact constructor expressions")
    ap.add_argument("--split", action="store_true",
                    help="split edge and terminal proofs, using ledgerFast")
    ap.add_argument("--chunk", type=int, default=64)
    args = ap.parse_args()
    if args.g < 1 or args.b < 0 or args.chunk < 2 or (args.split and args.b == 0):
        ap.error("invalid color count, defect or chunk size")
    generate(args.g, args.b, fast=args.compact, chunk=args.chunk)
    proofs(args.g, args.b, chunk=args.chunk)
    if args.split:
        split_edges(args.g, args.b)
        split_terminal(args.g, args.b)
