from ShapeDP import gen
P=gen(5,3)[-1]
def canon(x):
 return min(sum(1<<(m*5+(u*c+t*m)%5) for m in range(4) for c in range(5) if x>>(m*5+c)&1) for u in range(1,5) for t in range(5))
V={}
for x,v in P.items():
 k=canon(x)
 assert v==V.setdefault(k,v)
print('leaf count',len(P),'reps',len(V),flush=True)
D=['import A002956.TransferCache\n\nnamespace A002956.Transfer\n']
T=['import A002956.TransferReps53Data\nimport A002956.LargePairLedgerFast\nnamespace A002956.Transfer\nset_option maxHeartbeats 20000000\nset_option maxRecDepth 8192\n']
def tree(items,name,root):
 if not items:return '.empty'
 idx=len(items)//2
 k,(v,)=items[idx]
 split=len(items)>10
 l=tree(items[:idx],name+'l',split)
 r=tree(items[idx+1:],name+'r',split)
 expr=f'(.node {k} [{v}] {l} {r})'
 if not root:return expr
 D.append(f'def {name} : Cache := {expr}\n')
 T.append(f'theorem {name}_fast : {name}.check (Cache.guardBase (ProfileRow.ledgerFast 5 3)) = true := by')
 if split:T.append(f'  exact Cache.check_node (by decide +kernel) {name}l_fast {name}r_fast\n')
 else:T.append(f'  decide +kernel\n')
 return name
tree(sorted(V.items()),'rep53',True)
T.append('''theorem rep53_ok : rep53.check (Cache.guardBase (ProfileRow.ledgerBits 5 3)) = true := by
  rw [show ProfileRow.ledgerBits 5 3 = ProfileRow.ledgerFast 5 3 from
    funext fun x => (ProfileRow.ledgerFast_eq_bits x).symm]
  exact rep53_fast
''')
for arr,file in [(D,'TransferReps53Data'),(T,'TransferReps53')]:
 open('A002956/'+file+'.lean','w').write('\n'.join(arr)+'\nend A002956.Transfer\n')
