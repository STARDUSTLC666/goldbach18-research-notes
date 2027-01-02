"""Split the equality proof into kernel-checkable lemmas with explicit hypotheses."""
from pathlib import Path
import sys
root=Path(sys.argv[1])
out=root/"proof107"
out.mkdir(exist_ok=True)
cert=[]
weight=[]
for l in (root/'infer.cert').read_text().splitlines():
    t,i,j,*ds=l.split()
    ds=list(map(int,ds))
    cert.append((t,int(i),int(j),ds))
    weight.append(1+sum(weight[cert[x][3][0]] for x in ds) if t=='B' else 0)
ids={}
parts=[]
lookup={}
for n,(t,i,j,ds) in enumerate(cert):
    if t!='L':continue
    hyps=[cert[d][1:3]for d in ds]
    lines=[f'H {a} {b}' for a,b in hyps]
    lines.append(f'L {i} {j} '+' '.join(map(str,range(len(hyps)))))
    for a,b in reversed(hyps):lines.append(f'X {a} {b} {len(lines)-1}')
    lookup[n]=len(parts)
    (out/f'{len(parts)}.cert').write_bytes(('\n'.join(lines)+'\n').encode())
    parts.append((hyps,len(lines),0))
def cut(k):
    if k in ids:return ids[k]
    t,i,j,ds=cert[k]
    if t=='B' and weight[k]>int(sys.argv[2]):
        for x in ds:
            y=cert[x][3][0]
            if weight[y]>=25:cut(y)
    seq=[]; loc={};free={}
    def node(t,i,j,d):
        z=len(seq)
        seq.append((t,i,j,d))
        a=set()
        for x in d:
            if x>=0:a.update(free[x])
        if t=='X':a.discard((i,j))
        if t=='H':a.add((i,j))
        free[z]=a
        return z
    def collect(n):
        if n==-1:return -1
        if n in loc:return loc[n]
        if n in lookup:
            loc[n]=node('K',lookup[n],0,[collect(x)for x in cert[n][3]])
        elif n in ids:
            z=ids[n]
            d=[node('H',a,b,[])for a,b in parts[z][0]]
            loc[n]=node('K',z,0,d)
        else:
            t,i,j,d=cert[n]
            loc[n]=node(t,i,j,[collect(x)for x in d])
        return loc[n]
    a=collect(k)
    hyps=sorted(free[a])
    for i,j in reversed(hyps):a=node('X',i,j,[a])
    z=len(parts)
    ids[k]=z
    parts.append((hyps,len(seq),weight[k]))
    (out/f'{z}.cert').write_bytes((''.join(' '.join(map(str,(t,i,j,*d)))+'\n'for t,i,j,d in seq)).encode())
    return z
cut(len(cert)-1)
assert not parts[-1][0]
print(len(parts),sum(r[1] for r in parts),max(r[1]for r in parts),[r[1:]for r in parts[:6]],flush=True)
head="""import Reader107
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Shape107
"""
text=head
for i,(hyps,size,w) in enumerate(parts):
    sig=''.join(f'x.q {a}=x.q {b} → ' for a,b in hyps)
    text+=f"""
theorem cut{i} (x : Context) : {sig}False := by
  let p := box x
  have a : Base p := ⟨x.names⟩
  checkShapes x p a "proof107/{i}.cert"
"""

text+="""
theorem separated : Cluster sample := by unfold Cluster; decide +kernel

theorem noException : Impossible sample := by
  intro m q co inj surj denial base
  exact cutLAST ⟨m,q,co,inj,surj,denial,base⟩

theorem identify {m : Table} {q : Q} (h : Consistent sample m q) :
    Classified m := infer separated noException h
end Shape107
#print axioms Shape107.identify
""".replace('cutLAST',f'cut{len(parts)-1}')
(root/'Catalog107.lean').write_bytes(text.encode())
