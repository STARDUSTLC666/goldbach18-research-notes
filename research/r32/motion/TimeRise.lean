import TimeGap
import TimeSingle
/-! Strict increase at every pair of consecutive positive visits. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Time32
open Orbit31

lemma growth (l r : Tape) (y : Conf) (hit : Land (step (checkpoint l r)) y) :
    Rise (checkpoint l r) y := by
  obtain ⟨n,t,d,_⟩ := split_ones r
  rw [same_right d] at hit ⊢
  cases n with
  | zero =>
    obtain ⟨m,s,e,_⟩ := split_ones t
    change Land (step (checkpoint l (false::t))) y at hit
    change Rise (checkpoint l (false::t)) y
    rw [same_right (norm_cons e false)] at hit ⊢
    cases m with
    | zero => exact empty_growth l s hit
    | succ m =>
      cases m with
      | zero => exact one_growth l s hit
      | succ m => exact many_growth l s m hit
  | succ n =>
    cases n with
    | zero => exact singleton_growth l t hit
    | succ n =>
      cases n with
      | zero => exact False.elim (no_double l t hit)
      | succ n => exact ordinary_growth l t (n+2) (by omega) hit

lemma from_step {x : Conf} (c : Canonical x) (g : (step x).s=.O) :
    ∃ l r, step x=checkpoint l r := by
  obtain ⟨s,l,a,r⟩ := x
  change norm l=l ∧ norm r=r at c
  have z : norm r.tail=r.tail := by rw [←nt,c.2]
  refine ⟨l,r,?_⟩
  have b : norm (false::l)=push false l := by
    change push false (norm l)=_
    rw [c.1]
  cases s <;> cases a <;> simp [step,action] at g <;> simp [step,action,checkpoint,R,b,z]

lemma from_run {x : Conf} (c : Canonical x) {i : ℕ}
    (u : 0 < i) (a : (run step x i).s=.O) :
    ∃ l r, run step x i=checkpoint l r := by
  cases i with
  | zero => omega
  | succ i =>
    have can (n : ℕ) : Canonical (run step x n) := by
      induction n with
      | zero => exact c
      | succ n ih => exact canonical_step ih
    exact from_step (can i) a

lemma between {x : Conf} {i j : ℕ} (lt : i<j)
    (b : (run step x j).s=.O) (gap : ∀ t, i<t → t<j → (run step x t).s≠.O) :
    Land (step (run step x i)) (run step x j) := by
  have agree (k : ℕ) (l : i+1+k≤j) :
      run mask (step (run step x i)) k=run step x (i+1+k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run,ih (by omega),mask,ite_eq_right (gap (i+1+k) (by omega) (by omega))]
      rfl
  refine ⟨⟨j-(i+1),?_⟩,b⟩
  unfold Track
  rw [agree _ (by omega),Nat.add_sub_cancel' lt]

theorem successive {x : Conf} {i j : ℕ} (c : Canonical x) (u : 0 < i) (lt : i<j)
    (a : (run step x i).s=.O) (b : (run step x j).s=.O)
    (gap : ∀ t, i<t → t<j → (run step x t).s≠.O) :
    Rise (run step x i) (run step x j) := by
  obtain ⟨l,r,e⟩ := from_run c u a
  have g := between lt b gap
  rw [e] at g ⊢
  exact growth _ _ _ g

end New18.Room.Time32
#print axioms New18.Room.Time32.growth
#print axioms New18.Room.Time32.successive
