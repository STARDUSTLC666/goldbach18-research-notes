import ShortGap
import ShortSingle
import ShortRank
/-! Strict increase at every pair of consecutive positive visits. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Time32.Short
open Orbit31

lemma growth (l r : Tape) (y : Conf) (hit : Land (step (checkpoint l r)) y) :
    Up (checkpoint l r) y := by
  obtain ⟨n,t,d,_⟩ := split_ones r
  rw [same_right d] at hit ⊢
  cases n with
  | zero =>
    obtain ⟨m,s,e,_⟩ := split_ones t
    change Land (step (checkpoint l (false::t))) y at hit
    change Up (checkpoint l (false::t)) y
    rw [same_right (norm_cons e false)] at hit ⊢
    cases m with
    | zero => exact empty_up l s hit
    | succ m =>
      cases m with
      | zero => rw [hit.eq (shift_pair l s) rfl];exact shift l s
      | succ m => rw [hit.eq (shorten l s m) rfl];exact shorter l s m
  | succ n =>
    cases n with
    | zero => exact single_up l t hit
    | succ n =>
      cases n with
      | zero => exact False.elim (no_double l t hit)
      | succ n => exact block_up l t (n+2) (by omega) hit

theorem successive {x : Conf} {i j : ℕ} (c : Canonical x) (u : 0 < i) (lt : i<j)
    (a : (run step x i).s=.O) (b : (run step x j).s=.O)
    (gap : ∀ t, i<t → t<j → (run step x t).s≠.O) :
    Up (run step x i) (run step x j) := by
  obtain ⟨l,r,e⟩ := from_run c u a
  have g := between lt b gap
  rw [e] at g ⊢
  exact growth _ _ _ g


theorem count_bound (x : Conf) (n m : ℕ)
    (h : ∀ i ≤ n, (run step x i).l.length+(run step x i).r.length+1 ≤ m)
    (can : Canonical x) : count x (n+1) ≤ 16*(m+2)^3+1 := by
  apply count_ranked x n _ (rank m)
  · exact fun i u => under (h i u)
  intro i j u lt b a e gap
  exact rises (h i (by omega)) (successive can u lt a e gap)

theorem visits_bound (x : FullConf) (n m : ℕ) (a : ℤ)
    (safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ)) :
    visits x (n+1) ≤ 16*(m+2)^3+1 := by
  obtain ⟨c,w⟩ := clip_prefix x n m a safe
  rw [w.visits_eq (n+1) le_rfl]
  exact count_bound c n m w.width w.canonical

end New18.Room.Time32.Short
#print axioms New18.Room.Time32.Short.successive
#print axioms New18.Room.Time32.Short.count_bound
#print axioms New18.Room.Time32.Short.visits_bound
