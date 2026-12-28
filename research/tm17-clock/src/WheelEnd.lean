import WheelBase
/-! A two-pass return through the last two trial divisors.
All steps are ordinary transitions of the same table. -/
set_option autoImplicit false
namespace TM17.Recover.Wheel
open Split (trial counter)

theorem shifts (q : Slot) (s t : ℕ) (h : t%2=0) (l : Bits) :
    Run (table q) (counter 0 1 s t l []) (counter 0 1 (s+t) 0 l []) := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases z : t=0
    · subst t;exact Run.refl _
    obtain ⟨a,rfl⟩ : ∃ a, t=a+2 := ⟨t-2,by omega⟩
    have g := (increment q 0 0 s (a+1) l []).plus (wrap q 1 (s+1) a l [])
    rw [show s+(a+2)=s+1+1+a by omega]
    exact (Run.ofGo g).trans (ih a (by omega) (s+1+1) (by omega))

theorem lastDivisor (q : Slot) (b : ℕ) (l : Bits) :
    Run1 (table q) (trial 0 b l []) (wheel (b+3) l) := by
  have g := pass q 0 b l []
  rw [Nat.mod_one] at g
  have path := g.plus (found q 0 (b+1) l [])
  rw [show 0+(b+1)+1=b+2 by omega] at path
  have k : Go (table q) 2 (gate (b+2) 0 l []) (wheel (b+3) l) := by rfl
  exact Run1.ofGo (by omega) (path.plus k)

theorem finish (q : Slot) (s t : ℕ) (h : t%2=0) (l : Bits) :
    Run1 (table q) (counter 0 1 s t l []) (wheel (s+t+3) l) := by
  have b := retry q 0 0 (s+t) l []
  exact ((shifts q s t h l).trans (Run.ofGo b)).trans_run1 (lastDivisor q (s+t) l)

end TM17.Recover.Wheel
#print axioms TM17.Recover.Wheel.finish
