import AllExit
/-! Merge the composite exit E with N. The remaining tail of ones is
erased, and the next trial starts with a strictly smaller counter. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace SesameDown.Resume
open Penultimate
variable {k : ℕ} {M : Machine k} (c : Penultimate M)

theorem erase_tail (e : act M c.qE true = some (false,true,c.qB))
    (s b : ℕ) (l r : Bits) :
    Run M (R c.qE (one (s+2) (false::l)) (one (b+1) (false::r)))
      (c.roundCfg 0 b s l r) := by
  have a := Go.stepR e (one (s+2) (false::l)) (one b (false::r))
  have z := Go.sweepR c.cB1 b (false::one (s+2) (false::l)) (false::r)
  have h := a.plus z
  rw [rep_push] at h
  unfold roundCfg
  rw [Nat.zero_add]
  exact Run.ofGo h

theorem erase_resume (e : act M c.qE true = some (false,true,c.qB))
    {p j : ℕ} (hj : j+2 ≤ p) (l r : Bits) :
    Run M (c.doneCfg p j l r) (c.doneCfg p 0 l r) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => exact Run.refl _
    | succ j =>
      let a := p-(j+1)-2
      have le : p-(j+1)=a+2 := by unfold a;omega
      have h : Run M (c.doneCfg p (j+1) l r) (c.roundCfg 0 j a l r) := by
        unfold doneCfg
        rw [ite_eq_right (Nat.succ_ne_zero _),le]
        exact erase_tail c e a j l r
      obtain ⟨i,hi,_,_,g⟩ := c.rounds j 0 j a l r (Nat.zero_add j)
      rw [show j+a+3=p by unfold a;omega] at g
      exact (h.trans g).trans (ih i (by omega) (by omega))

theorem same_exit (e : act M c.qE true = some (false,true,c.qB))
    {p : ℕ} (hp : 2 ≤ p) (l r : Bits) :
    Run1 M (c.entryCfg p l r) (R c.qD (one p (false::l)) (false::r)) := by
  obtain ⟨j,hj,_,_,g⟩ := c.largest p hp l r
  exact g.trans_run (erase_resume c e hj l r)

theorem joined (e : c.qE = c.qN) {p : ℕ} (hp : 2 ≤ p) (l r : Bits) :
    Run1 M (c.entryCfg p l r) (R c.qD (one p (false::l)) (false::r)) :=
  same_exit c (by rw [e];exact c.cN1) hp l r

end SesameDown.Resume
#print axioms SesameDown.Resume.erase_resume
#print axioms SesameDown.Resume.same_exit
#print axioms SesameDown.Resume.joined
