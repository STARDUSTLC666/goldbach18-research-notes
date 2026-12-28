import SweepCarry57
import SweepBound57
/-! Exact capacity of finite unary histograms with binary overwrites.
The final blank condition rejects every overflow. Endpoints are
jointly observable and can apply an arbitrary predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Sweep57.Counter
variable {k m n i : ℕ} (h : 0 < k)

def counter (h : 0 < k) (m : ℕ) (P : ℕ → Prop) : Grid Bool k m where
  init := true
  final := fun b => b = false
  rule := fun _ => update
  accept := fun x y => x = digits m h 0 ∧ ∃ j, j < k^m ∧ P j ∧ y = digits m h j

lemma first (k i : ℕ) : bit k i 0 = true := by simp [bit]

lemma force {y : Cut k m} {col : ℕ → Bool}
    (u : col 0 = true)
    (step : ∀ a : Fin m, update (digits m h i a) (y a) (col a.val) (col (a.val+1))) :
    y = digits m h (i+1) ∧ col m = bit k i m := by
  have marks (a : ℕ) (b : a ≤ m) : col a = bit k i a := by
    induction a with
    | zero => rw [u, first]
    | succ a ih =>
      have r := step ⟨a,b⟩
      change update (digit h i a) _ (col a) (col (a+1)) at r
      rw [ih (by omega)] at r
      exact (unique r (advance h i a)).2
  refine ⟨?_,marks m le_rfl⟩
  funext a
  have r := step a
  rw [marks a.val a.isLt.le] at r
  exact (unique r (advance h i a.val)).1

theorem tight (P : ℕ → Prop) :
    (counter h m P).Valid n ↔ n < k^m ∧ P n := by
  constructor
  · rintro ⟨q,t,⟨a,j,b,c,e⟩, init,fin,trans⟩
    have state (i : ℕ) (d : i ≤ n) : q i = digits m h i := by
      induction i with
      | zero => exact a
      | succ i ih =>
        have z (r : Fin m) := trans r i d
        rw [ih (by omega)] at z
        exact (force h (init i d) z).1
    have clean (i : ℕ) (d : i < n) : bit k i m = false := by
      have z (r : Fin m) := trans r i d
      rw [state i d.le] at z
      exact (force h (init i d) z).2.symm.trans (fin i d)
    have bound : n < k^m := by
      have pow : 0 < k^m := pow_pos h _
      by_contra! wide
      have broken := clean (k^m-1) (by omega)
      unfold bit at broken
      rw [Nat.div_eq_of_lt (by omega : k^m - 1 < k^m),
        Nat.sub_add_cancel pow, Nat.div_self pow] at broken
      contradiction
    have same := injective h bound b ((state n le_rfl).symm.trans e)
    exact ⟨bound,same.symm ▸ c⟩
  rintro ⟨bound,c⟩
  refine ⟨digits m h,bit k,⟨rfl,n,bound,c,rfl⟩,fun i _ => first k i,?_,
    fun a i _ => advance h i a.val⟩
  intro i hi
  change bit k i m = false
  unfold bit
  rw [Nat.div_eq_of_lt (by omega : i+1 < k^m)]
  exact decide_eq_false (Nat.not_lt_zero _)

/-- Every prime may be accepted soundly in the grid model exactly
when its tail length fits within the available state vectors. -/
theorem capacity (h : 0 < k) {p : ℕ} (hp : 4 ≤ p) (pr : p.Prime) :
    (∃ g : Grid Bool k m, g.Valid (p-3) ∧
      ∀ q : ℕ, 4 ≤ q → g.Valid (q-3) → q.Prime) ↔ p-3 < k^m := by
  constructor
  · rintro ⟨g, run, sound⟩
    exact bound g hp run (fun q l _ _ bad e => bad (sound q (by omega) e))
  intro small
  let P := fun n : ℕ => (n+3).Prime
  refine ⟨counter h m P, (tight h P).mpr ⟨small, ?_⟩, ?_⟩
  · unfold P
    rwa [Nat.sub_add_cancel (by omega : 3 ≤ p)]
  intro q l e
  have z := ((tight h P).mp e).2
  unfold P at z
  rwa [Nat.sub_add_cancel (by omega : 3 ≤ q)] at z

end Goldbach18.Sweep57.Counter
#print axioms Goldbach18.Sweep57.Counter.tight
#print axioms Goldbach18.Sweep57.Counter.capacity
