from AuditSplit import *
from itertools import groupby
def word(B):
    a='[]'
    for k,r in groupby(reversed(B)):
        a=f"({'one' if k else 'zero'} {len(list(r))} {a})"
    return a
print("""import KStart17
import Guard17
/-! A negative run certificate for the K-start, O0=1LL experiment. -/
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 10000000
namespace TM17.Split
open TM17.Guard

/-- On O0, the blank between the two blocks for (7,5) is at relative position −8. -/
def away (x : Tape 17) : Bool :=
  x.s != 14 || x.here || x.left[7]?.getD false

theorem awaySafe (x : Tape 17) (ok : away x = true) : view x ≠ signal 7 5 := by
  intro eq
  have a : x.s = 14 := congrArg Prod.fst eq
  have b : x.here = false := congrArg (fun c : Config 17 => c.2 0) eq
  have d : x.left[7]?.getD false = false := by
    have u := congrArg (fun c : Config 17 => c.2 (.negSucc 7)) eq
    exact u.trans (by decide : (signal 7 5).2 (.negSucc 7) = false)
  simp [away,a,b,d] at ok

private theorem plain {n : ℕ} {x y : Tape 17} (h : Go (table none) n x y) :
    Cert (table hook) (signal 7 5) n x y := by
  have g := iterate_sound h
  exact ⟨(independence hook g le_rfl).trans g,
    fun _ lt e => avoids hook g lt e ⟨rfl,signalRead 7 5⟩⟩

private theorem slot {x y : Tape 17} (ok : away x = true) (h : Go (table hook) 1 x y) :
    Cert (table hook) (signal 7 5) 1 x y := by
  refine ⟨iterate_sound h,?_⟩
  intro t lt eq
  rw [show t=0 by omega] at eq
  exact awaySafe x ok (Option.some.inj eq)

""")
visits=[i for i,h,s,t in run(rows(RAW),state='K',limit=14609) if i>=1662 and s=='O' and h not in t]
steps=sorted(set(range(1662,14609,300))|{14609}|set(visits)|{i+1 for i in visits})
prev="out7"
res=""
for i,h,s,t in run(rows(RAW),state='K',limit=14610):
    if i not in steps[1:]:continue
    t1="endK" if i==14609 else f"snap{i}"
    st=ord(s)-65
    left=word([j in t for j in range(h-1,-11,-1)])
    right=word([j in t for j in range(h,40)])
    length=i-steps[steps.index(i)-1]
    print(f"def {t1} : Tape 17 := R {st} {left} {right}")
    print(f"private theorem part{i} : Cert (table hook) (signal 7 5) {length} {prev} {t1} := by")
    if i-1 in visits: print("  exact slot (by decide) rfl")
    else: print("  apply plain\n  unfold Go\n  decide +kernel")
    res=f"({res}.add part{i})" if res else f"part{i}"
    prev=t1
print("theorem badPath : Cert (table hook) (signal 7 5) 12947 out7 endK :=")
print("  "+res)
print("""
theorem endKStopped : step (table hook) (view endK) = none := rfl

private theorem chain (m n i : ℕ) (eq : m+n=i) {x y z : Config 17}
    (a : run (table hook) x m = some y) (b : run (table hook) y n = some z) :
    run (table hook) x i = some z := by
  subst i
  rw [run_add,a]
  exact b

theorem wrongStop :
    run (table hook) (blank 10) 14609 = some (view endK) ∧ step (table hook) (view endK) = none :=
  ⟨chain 1662 12947 14609 (by decide) (coldSignal.trans (congrArg some out7View.symm)) badPath.dest, endKStopped⟩

theorem missesTwelve (t : ℕ) : run (table hook) (signal 7 3) t ≠ some (signal 7 5) := by
  rw [← out7View]
  exact badPath.never endKStopped (awaySafe _ (by decide)) t

end TM17.Split
#print axioms TM17.Split.wrongStop
#print axioms TM17.Split.missesTwelve
""")
