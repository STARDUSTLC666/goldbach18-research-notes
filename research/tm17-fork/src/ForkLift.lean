import ForkCore
/-! O0=1LL and the fixed trial core turn an odd success into
a positive marker on a larger operand. The continuation is open. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Fork
open Split (counter trial mark)
variable (o : Ports) (l r : Bits) {p q n a : ℕ}

theorem startL (q : ℕ) :
    Go (table o) 8 (gate q 0 l (zero 3 r)) (counter 1 0 1 q l r) := by rfl

theorem shifts (a b s t : ℕ) (h : t%2=0) (one : a+b=1) :
    Run (table o) (counter a b s t l r) (counter a b (s+t) 0 l r) := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases z : t=0
    · subst t;exact Run.refl _
    obtain ⟨i,rfl⟩ : ∃ i, t=i+2 := ⟨t-2,by omega⟩
    rw [show s+(i+2)=s+1+1+i by omega]
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ : a=0 ∧ b=1 ∨ a=1 ∧ b=0 := by omega
    · exact (Run.ofGo ((increment o 0 0 s (i+1) l r).plus (wrap o 1 (s+1) i l r))).trans
        (ih i (by omega) (s+1+1) (by omega))
    exact (Run.ofGo ((wrap o 1 s (i+1) l r).plus (increment o 0 0 (s+1) i l r))).trans
      (ih i (by omega) (s+1+1) (by omega))

theorem oddLift (odd : q%2=1) :
    Run1 (table o) (gate q 0 l (zero 3 r)) (gate (q+3) 0 l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  have h := (startL o l r (i+1)).plus (wrap o 1 1 i l r)
  have m := shifts o l r 0 1 2 i (by omega) (by decide)
  have endTest := retry o 0 0 (2+i) l r
  have test := pass o 0 (2+i) l r
  rw [Nat.mod_one] at test
  have y := found o 0 (2+i+1) l r
  rw [show 0+(2+i+1)+1=i+1+3 by omega] at y
  exact (Run1.ofGo (by omega) h).trans_run (m.trans (Run.ofGo ((endTest.plus test).plus y)))

theorem evenLift (even : q%2=0) :
    Run1 (table o) (gate q 0 l (zero 3 r)) (gate (q+3) 1 l r) := by
  have m := shifts o l r 1 0 1 q even (by decide)
  have y := found o 1 (1+q) l r
  rw [show 1+(1+q)+1=q+3 by omega] at y
  exact (Run1.ofGo (by decide) (startL o l r q)).trans_run (m.trans (Run.ofGo y))

theorem back (dir : o.peek=false) (pos : 1≤a) (lt : a+1≤n) (x r : Bits) :
    Go (table o) (n+2-a) (gate n a x r)
      (L 2 (false::x) (one (n+1) (false::r))) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  have h : Go (table o) 1 (gate n (b+1) x r)
      (L 2 (one (n+1-(b+1)) (false::x)) (one (b+1) (false::r))) := by
    cases o; cases ‹Bool› <;> first | rfl | contradiction
  have g := Go.sweepL (show act (table o) 2 true=some (true,false,2) from rfl)
    (n+1-(b+1)) (false::x) (one (b+1) (false::r))
  unfold one at g
  rw [rep_add,show n+1-(b+1)+(b+1)=n+1 by omega] at g
  exact (h.plus g).time (by omega)

end TM17.Fork
#print axioms TM17.Fork.oddLift
#print axioms TM17.Fork.evenLift
#print axioms TM17.Fork.back
