"""Generate shared backward subproofs. Every edge and terminal is checked in Lean."""
from AuditSplit import *
from itertools import groupby
from collections import Counter
from full import finite
def word(B):
    a='[]'
    for k,r in groupby(reversed(B)):
        a=f"({'one' if k else 'zero'} {len(list(r))} {a})"
    return a
def tape(k):
    h,s,t=k
    left=word([j in t for j in range(h-1,-26,-1)])
    right=word([j in t for j in range(h,17)])
    return f'R {ord(s)-65} {left} {right}'
def hole(o):
    w,d,s=o
    return f'(some ({str(w=="1").lower()},{str(d=="R").lower()},{ord(s)-65}))'
graph={}; points=set()
for o,(tr,ov,why) in finite.items():
    for n,(a,b) in enumerate(zip(tr,tr[1:])):
        if n in ov:points.update((a,b));continue
        assert graph.setdefault(a,b)==b
    points.add(tr[-1])
points.update(x for x,count in Counter(graph.values()).items() if count>1)
print("""import Orbit17
/-! Generated from genFinite.py. Each segment has a certified endpoint.
No first-visit or bound on the number of visits is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000
namespace TM17.Split.Orbit
open TM17.Guard
""")
seen={};proofs={}
def idof(x):
    if x not in seen:
        seen[x]=len(seen)
        print(f'private def f{seen[x]} : Tape 17 := {tape(x)}')
    return seen[x]
for e,(tr,ov,why) in finite.items():
    op=hole(e)
    i,j=0,0
    legs=[]
    while i<len(tr)-1:
        a=idof(tr[i])
        if i in ov:
            h,s,t=tr[i];v={x-h for x in t}
            diff=sorted(v^pp(11,3),key=abs)[0]
            b=idof(tr[i+1])
            leg=f'(atom (o := {op}) (x := f{a}) (y := f{b}) rfl ({diff}) (by decide))'
            i+=1
        else:
            j=i+1
            while tr[j] not in points and j-i<300:j+=1
            b=idof(tr[j])
            if a not in proofs:
                print(f'private theorem g{a} : Go (table none) {j-i} f{a} f{b} := by\n  unfold Go\n  decide +kernel')
                proofs[a]=b
            assert proofs[a]==b
            leg=f'(quiet {op} g{a})'
            i=j
        legs.append(leg)
    print(f'\ntheorem safe{e} : Safe {op} (signal 7 5) := by')
    print("  have eq : view f0=signal 7 5 := viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 16 allZero_nil)")
    print("  rw [←eq]")
    for leg in legs:print(f"  apply ahead {leg}")
    if why=='halt':
        print("  exact halted rfl (fun eq => (by decide : (4 : Fin 17) ≠ 14) (congrArg Prod.fst eq))")
    else:
        print(f"  exact drift _ rfl rfl (allZero_zero {16-tr[-1][0]} allZero_nil)")
print("""
end TM17.Split.Orbit
#print axioms TM17.Split.Orbit.safe1LC
#print axioms TM17.Split.Orbit.safe0RQ
""")
