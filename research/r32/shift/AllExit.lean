import Sesame7EarlierResidue
/-! Resume the descending trial after finding a nontrivial divisor.
The only assumption beyond the fixed core is the E1 action. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace SesameDown.Resume
open Penultimate
variable {k : ℕ} {M : Machine k} (c : Penultimate M)

def Continue : Prop :=
  act M c.qE true=some (true,true,c.qD) ∨
  act M c.qE true=some (true,false,c.qJ)

theorem extra (e : Continue c) (a b : ℕ) (l r : Bits) :
    Run M (R c.qE (one (a+2) (false::l)) (one (b+1) (false::r)))
      (R c.qD (one (a+3) (false::l)) (one b (false::r))) := by
  let u := one (a+1) (false::l)
  let v := one b (false::r)
  rcases e with h|h
  · exact Run.ofGo (Go.stepR h (true::u) v)
  have A := Go.stepL h (true::u) v
  have B := Go.stepR c.cJ1 u (true::v)
  have C := Go.stepR c.cC1 (true::u) v
  exact Run.ofGo ((A.plus B).plus C)

theorem resume (e : Continue c) {p j : ℕ} (hj : j+2 ≤ p) (l r : Bits) :
    Run M (c.doneCfg p j l r) (c.doneCfg p 0 l r) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => exact Run.refl _
    | succ j =>
      let a := p-(j+1)-2
      have le : p-(j+1)=a+2 := by unfold a;omega
      have h : Run M (c.doneCfg p (j+1) l r)
          (R c.qD (one (a+3) (false::l)) (one j (false::r))) := by
        unfold doneCfg
        rw [ite_eq_right (Nat.succ_ne_zero _),le]
        exact extra c e a j l r
      cases j with
      | zero =>
        rw [show a+3=p by unfold a;omega] at h
        exact h
      | succ j =>
        have b := c.continueD (a+1) j l r
        obtain ⟨i,hi,_,_,g⟩ := c.rounds j 0 j (a+1) l r (Nat.zero_add j)
        rw [show j+(a+1)+3=p by unfold a;omega] at g
        exact ((h.trans b).trans g).trans (ih i (by omega) (by omega))

theorem exit (e : Continue c) {p : ℕ} (hp : 2 ≤ p) (l r : Bits) :
    Run1 M (c.entryCfg p l r) (R c.qD (one p (false::l)) (false::r)) := by
  obtain ⟨j,hj,_,_,g⟩ := c.largest p hp l r
  exact g.trans_run (resume c e hj l r)

end SesameDown.Resume
#print axioms SesameDown.Resume.extra
#print axioms SesameDown.Resume.resume
#print axioms SesameDown.Resume.exit
