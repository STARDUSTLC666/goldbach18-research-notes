"""Rebuild the six finite witnesses. Lean checks each predicted tape and time."""
from contextlib import redirect_stdout
from io import StringIO
from metric import duration
from route import emit
from Long17 import ACTIONS
from pathlib import Path
from sys import argv
with redirect_stdout(StringIO()):
    entries=emit()
clocks={}
calls=[]
def mark(n,l,r,L,R):
    a,b=duration(n)
    clocks[n]=(a,b)
    calls.append((n,l,r,L+'0'+'11'+'0'*(n-1)+'|0'+R,
                  L+'0'+'1'*(n-b)+'0|'+'1'*b+'0'+R))
for t,p,q,k,z in entries:
    K='1'*k+'0'*z
    mark(p,'[false,false]',f'(one {q} (false::one {k} (zero {z} [])))','00','1'*q+'0'+K)
    if duration(p)[1]==0:
        mark(q,f'(firstWord {p} [])',f'(one {k} (zero {z} []))','000'+'1'*p,K)

def wait(m,src,dst):
    start,s=src
    target,goal=dst
    j=start.index('|')
    h=target.index('|')
    cells=list(start.replace('|',''))
    need=list(target.replace('|',''))
    assert len(cells)==len(need)==118
    for n in range(800):
        if (s,j)==(goal,h) and cells==need:return n
        w,d,s=m[s+cells[j]]
        cells[j]=w
        j+=1 if d=='R'else -1
        assert 0<=j<len(cells)
    raise ValueError((start,target,s,j))

rows=(Path(__file__).parent/'controls/finite/expected/neighborSix.log').read_text().splitlines()
reps={}
for row in rows:
    before,t=row.split('after ')
    steps=int(t.split()[0])
    updates=dict(a.split('=')for a in before.split())
    if steps not in reps or len(updates)<len(reps[steps]):reps[steps]=updates
assert len(reps)==6
schedules=[]
def op(action):
    w,d,s=action
    return 'some ('+str(w=='1').lower()+','+str(d=='R').lower()+','+str(ord(s)-65)+')'
def controller(m):
    return '⟨'+',\n    '.join('('+op(m[s+'0'])+','+op(m[s+'1'])+')'for s in 'CDJOPQ')+'⟩'
for t,updates in sorted(reps.items()):
    m=ACTIONS | updates
    src=('000|'+'0'*115,'A')
    gaps=[]
    for n,l,r,x,y in calls:
        gaps.append(wait(m,src,(x,'B')))
        src=(y,'D')
    tail=wait(m,src,('000'+'1'*89+'0'+'1'*11+'01|1'+'0'*11,'E'))
    assert sum(gaps)+sum(clocks[n][0]for n,*_ in calls)+tail==t
    schedules.append((t,m,gaps,tail))
header="""set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked"""
if len(argv)==1:
    print('import FamilyTrace')
    print(header)
    for n,(t,f) in sorted(clocks.items()):
        print(f'def n{n} : Clock := ⟨{n},{t},{f},by decide,t{n},z{n}⟩')
    for i,(t,m,gaps,tail) in enumerate(schedules):
        print(f'def machine{i} : Controller :=\n  '+controller(m))
    print('def waits (idx a b c d e f : ℕ) : ℕ := match idx with\n  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f')
    print('def itinerary (i : ℕ) : List Call := [')
    for a,(n,l,r,_,_) in enumerate(calls):
        g=[x[2][a] for x in schedules]
        u=str(g[0])if len(set(g))==1 else 'waits i '+' '.join(map(str,g))
        print(f'  ⟨{u},n{n},{l},{r}⟩'+(','if a+1<len(calls)else ']'))
    print('end TM17.Long.Family')
else:
    i=int(argv[1])
    t,m,gaps,tail=schedules[i]
    print('import FamilyPlan')
    print(header)
    print(f"""theorem proof{i} : certified machine{i} {t} {tail} (itinerary {i})=true := by decide +kernel
theorem result{i} : Reject (fill machine{i}) {t} := reject proof{i} (by decide)
end TM17.Long.Family
#print axioms TM17.Long.Family.result{i}""")
