import RefillRise
/-! O0=1LL provides a third refill using two successive trial counters.
This variant starts directly in A. The internal word is not required to
be prime. The older R76 counter argument is adapted to a general exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Refill
open Split (trial counter trialCost)
abbrev long : Slot := some (true,false,11)
abbrev machine := table long

variable (l r : Bits) {p q n e t : ℕ}

theorem anyCap (o0 : Slot) (sum : e+t+2=n) :
    ∃ a, a≤e ∧ Go (table o0) (trialCost e t) (trial e t l r) (gate n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass o0 0 t l r
    rw [Nat.mod_one] at h
    have y := found o0 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at y
    exact ⟨0,le_rfl,h.plus y⟩
  | succ e ih =>
    have h := pass o0 (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have y := found o0 (e+1) (t+1) l r
      rw [show e+1+(t+1)+1=n by omega] at y
      exact ⟨e+1,le_rfl,h.plus y⟩
    · rw [ite_eq_right edge]
      obtain ⟨i,ui,rest⟩ := ih (t:=t+1) (by omega)
      have bound := Nat.mod_lt t (by omega : 0<e+2)
      have move := retry o0 (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨i,by omega,(h.plus (move.plus rest)).time (by omega)⟩

theorem startL (q : ℕ) :
    Go machine 8 (gate q 0 l (zero 3 r)) (counter 1 0 1 q l r) := by rfl

theorem shifts (a b s t : ℕ) (h : t%2=0) (one : a+b=1) :
    Run machine (counter a b s t l r) (counter a b (s+t) 0 l r) := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases z : t=0
    · subst t;exact Run.refl _
    obtain ⟨i,rfl⟩ : ∃ i, t=i+2 := ⟨t-2,by omega⟩
    rw [show s+(i+2)=s+1+1+i by omega]
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ : a=0 ∧ b=1 ∨ a=1 ∧ b=0 := by omega
    · exact (Run.ofGo ((increment long 0 0 s (i+1) l r).plus (wrap long 1 (s+1) i l r))).trans
        (ih i (by omega) (s+1+1) (by omega))
    exact (Run.ofGo ((wrap long 1 s (i+1) l r).plus (increment long 0 0 (s+1) i l r))).trans
      (ih i (by omega) (s+1+1) (by omega))

theorem oddLift (odd : q%2=1) :
    Run1 machine (gate q 0 l (zero 3 r)) (gate (q+3) 0 l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  have h := (startL l r (i+1)).plus (wrap long 1 1 i l r)
  have m := shifts l r 0 1 2 i (by omega) (by decide)
  have endTest := retry long 0 0 (2+i) l r
  have test := pass long 0 (2+i) l r
  rw [Nat.mod_one] at test
  have y := found long 0 (2+i+1) l r
  rw [show 0+(2+i+1)+1=i+1+3 by omega] at y
  exact (Run1.ofGo (by omega) h).trans_run (m.trans (Run.ofGo ((endTest.plus test).plus y)))

theorem evenLift (even : q%2=0) :
    Run1 machine (gate q 0 l (zero 3 r)) (gate (q+3) 1 l r) := by
  have m := shifts l r 1 0 1 q even (by decide)
  have y := found long 1 (1+q) l r
  rw [show 1+(1+q)+1=q+3 by omega] at y
  exact (Run1.ofGo (by decide) (startL l r q)).trans_run (m.trans (Run.ofGo y))

theorem stack (hp : 2≤p) (odd : q%2=1) :
    Run1 machine (gate q 0 (pre p l) (zero 6 r))
      (trial (q+7) (p-2) (false::l) (true::r)) := by
  have h := oddLift (pre p l) (zero 3 r) odd
  have z := evenLift (pre p l) r (by omega : (q+3)%2=0)
  have j := join long l r hp (by decide : 1≤1) (by omega : 1+1≤q+3+3)
  exact h.trans_run (z.run.trans (Run.ofGo j))
end TM17.Refill
#print axioms TM17.Refill.anyCap
#print axioms TM17.Refill.startL
#print axioms TM17.Refill.oddLift
#print axioms TM17.Refill.evenLift
#print axioms TM17.Refill.stack

