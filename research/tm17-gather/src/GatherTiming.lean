import GatherReturn
import Mathlib.Tactic.Ring
/-! Exact additional run time from a successful right gate to E0.
The two counter lifts contribute quadratics, independent of p. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Gather
open Split (counter trial sweepCost passCost testTime)
variable (o : Slot) (l r : Bits) {p q : ℕ}

theorem pairTime (a b s t : ℕ) (h : t%2=0) (one : a+b=1) :
    Go (table o) (t*(2*s+t+8))
      (counter a b s t l r) (counter a b (s+t) 0 l r) := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases z : t=0
    · subst t;rw [Nat.zero_mul];rfl
    obtain ⟨i,rfl⟩ : ∃ i,t=i+2 := ⟨t-2,by omega⟩
    rw [show s+(i+2)=s+1+1+i by omega]
    have tail := ih i (by omega) (s+1+1) (by omega)
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ : a=0 ∧ b=1 ∨ a=1 ∧ b=0 := by omega
    · exact (((increment o 0 0 s (i+1) l r).plus
        (wrap o 1 (s+1) i l r)).plus tail).time (by ring)
    exact (((wrap o 1 s (i+1) l r).plus
      (increment o 0 0 (s+1) i l r)).plus tail).time (by ring)

theorem zeroPass (n : ℕ) : passCost 0 n=4+n*(n+10) := by
  have eq : sweepCost 0 n=n*(n+10) := by
    induction n with
    | zero => rfl
    | succ n h =>
      rw [sweepCost,Nat.mod_one,ite_eq_left rfl,h]
      ring
  rw [passCost,eq]

theorem oddTime (odd : q%2=1) :
    Go (table o) (2*q*q+24*q+35) (gate q 0 l (zero 3 r)) (gate (q+3) 0 l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  have h := (startL o l r (i+1)).plus (wrap o 1 1 i l r)
  have m := pairTime o l r 0 1 2 i (by omega) (by decide)
  have endTest := retry o 0 0 (2+i) l r
  have test := pass o 0 (2+i) l r
  rw [Nat.mod_one,zeroPass] at test
  have y := found o 0 (2+i+1) l r
  rw [show 0+(2+i+1)+1=i+1+3 by omega] at y
  exact ((((h.plus m).plus endTest).plus test).plus y).time (by ring)

theorem evenTime (even : q%2=0) :
    Go (table o) (q*q+11*q+12) (gate q 0 l (zero 3 r)) (gate (q+3) 1 l r) := by
  have m := pairTime o l r 1 0 1 q even (by decide)
  have y := found o 1 (1+q) l r
  rw [show 1+(1+q)+1=q+3 by omega] at y
  exact (((startL o l r q).plus m).plus y).time (by ring)

def bothTime (p q : ℕ) :=
  testTime p+(q+2)+testTime q+(3*q*q+41*q+92)

theorem positiveTime (hp : p.Prime) (hq : q.Prime) (odd : q%2=1) :
    Go (table o) (bothTime p q) (entry p q l (zero 8 r)) (outlet p q l r) := by
  have f := forward o l (zero 8 r) hp hq.two_le
  have g := primeTest o hq (pre p l) (zero 8 r)
  have h := oddTime o (pre p l) (zero 5 r) odd
  have w := evenTime o (pre p l) (zero 2 r) (by omega : (q+3)%2=0)
  have d : Go (table o) 3 (gate (q+6) 1 (pre p l) (zero 2 r)) (outlet p q l r) := rfl
  exact ((((f.plus g).plus h).plus w).plus d).time (by unfold bothTime;ring)

end TM17.Gather
#print axioms TM17.Gather.pairTime
#print axioms TM17.Gather.positiveTime
