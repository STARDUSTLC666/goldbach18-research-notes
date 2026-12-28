"""Create an independently checkable proof by composing tested macro steps."""
from metric import duration
def emit():
    print("""import LongMetric
import LongTail
/-! Regenerate with route.py. Each time, tape, and transition is checked
by the kernel. Three anomalous continuations are verified with the arbitrary-tail lemmas. -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
namespace TM17.Long.Checked
open Split (testTime mark)
def start : Tape 17 := R 0 (zero 3 []) (zero (7+108) [])
def entry (p q k z : ℕ) := pairZ p q [] (one k (zero z []))
def report (p q k z : ℕ) := testingZ p q [] (one k (zero z []))

theorem primeMove (p q k z t : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (eq : exitTime p q = t) :
    Go table t (entry p q k z) (report p q k z) :=
  (exitZ hp hq [] _).time eq

theorem mergeMove (p q z t : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (eq : mergeTime p q = t) :
    Go table t (entry p q 0 (z+2)) (entry (p+q) 2 0 z) :=
  (doubleZ hp hq [] _).time eq

theorem leftMove (p q k z t : ℕ) (hp : 2≤p) (h : ¬Nat.Prime p)
    (eq : leftTime p = t) :
    Go table t (entry p q k z) (entry (p-1) (q+1) k z) :=
  (leftPairZ hp h q [] _).time eq

theorem rightMove (p q k z t : ℕ) (hp : Nat.Prime p) (hq : 2≤q) (h : ¬Nat.Prime q)
    (eq : rightTime p q = t) :
    Go table t (entry p q k z) (entry (p-1) q (k+1) z) :=
  (rightZ hp hq h [] _).time eq

theorem appendStep {a b c : Tape 17} {m n : ℕ}
    (h : Go table m a b) (g : Go table n b c) (i : ℕ) (e : m+n=i) :
    Go table i a c := (h.plus g).time e

theorem bootPart : Go table 69 start (entry 2 2 0 108) := bootAnyZ [] (zero 108 [])
""")
    p=q=2
    k=0
    z=108
    n=69
    anchor='bootPart'
    trace=[]
    def pair(a,b,c,d):
        return f'(entry {a} {b} {c} {d})'
    def report(a,b,c,d):
        return f'(report {a} {b} {c} {d})'
    def add(t,src,dst,proof,label=""):
        nonlocal n,anchor
        n+=t
        name=label or f'path{n}'
        print(f'private theorem jump{n} : Go table {t} {src} {dst} :=\n  {proof}')
        print(f'theorem {name} : Go table {n} start {dst} :=\n  appendStep {anchor} jump{n} {n} rfl')
        anchor=name
    for _ in range(500):
        src=pair(p,q,k,z)
        s=p+q
        assert s+k+z==112
        a,b=duration(p);c,d=duration(q)
        t=a+q+3+c
        trace.append((n,p,q,k,z))
        if b:
            t=a+5*(b-1)+2*p+12
            add(t,src,pair(p-1,q+1,k,z),f'leftMove {p} {q} {k} {z} {t} (by decide) (by decide) (by unfold leftTime; rw [t{p},z{p}])')
            p-=1;q+=1
        elif d:
            t+=5*(d-1)+2*p+q+11
            add(t,src,pair(p-1,q,k+1,z),f'rightMove {p} {q} {k} {z} {t} (by decide) (by decide) (by decide) (by unfold rightTime exitTime; rw [t{p},t{q},z{q}])',f'failure{p}')
            p-=1;k+=1
        elif k==0:
            t+=2*s+15
            rw=f't{p},t{q}' if p!=q else f't{p}'
            add(t,src,pair(s,2,0,z-2),f'mergeMove {p} {q} {z-2} {t} (by decide) (by decide) (by unfold mergeTime exitTime; rw [{rw}])')
            p=s;q=2;z-=2
        else:
            dst=report(p,q,k,z)
            add(t,src,dst,f'primeMove {p} {q} {k} {z} {t} (by decide) (by decide) (by unfold exitTime; rw [t{p},t{q}])',f'corrupt{p}')
            if (p,q,k)==(79,17,2):p,q,k,z,t=78,20,2,z-2,203
            elif (p,q,k)==(67,29,4):p,q,k,z,t=96,4,1,z-1,251
            elif (p,q,k)==(89,11,1):break
            else:raise ValueError((p,q,k))
            add(t,dst,pair(p,q,k,z),'from79' if t==203 else 'from67')
    assert n==18641692,(n,p,q,k,z)
    print("""
def lastCell : Tape 17 :=
  R 4 (true::false::one 11 (false::one 89 (zero 3 []))) (true::zero 11 [])
""")
    add(5,dst,'lastCell','from89','finished')
    print("""
theorem startView : view start = blank 0 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero 3 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 114 allZero_nil j

theorem halt18641697 :
    run table (blank 0) 18641697 = some (view lastCell) ∧ step table (view lastCell)=none := by
  have eq := iterate_sound finished
  rw [startView] at eq
  exact ⟨eq,rfl⟩

end TM17.Long.Checked
#print axioms TM17.Long.Checked.failure89
#print axioms TM17.Long.Checked.corrupt79
#print axioms TM17.Long.Checked.halt18641697""")
    return trace
if __name__=='__main__': emit()
