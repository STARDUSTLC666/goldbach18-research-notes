import GoldbachDeficitTail

/-!
# Common exceptions for two arbitrary good fibers and all their supersets
-/

namespace DeficitPair
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitLower DeficitMass DeficitBudget DeficitTail DeficitMoment PrimeFamilies
open ProductScarce (size)

def missing (X Y : Finset ℕ) (p : ℕ) := thin X p ∪ thin Y p
def both (N m l : ℕ) := small N m ∩ small N l

def failures (N m l : ℕ) (X Y : Finset ℕ) (η : ℝ) :=
  (both N m l).filter fun p => η ≤ share (missing X Y) p

theorem fraction {p : ℕ} (hp : p.Prime) (X Y : Finset ℕ) :
    share (missing X Y) p ≤ share (thin X) p + share (thin Y) p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [share,share,share,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le (thin X p) (thin Y p))
    (by linarith)

theorem union_bound {N m l : ℕ} {X Y : Finset ℕ}
    (hx : deficit N m X < threshold N) (hy : deficit N l Y < threshold N) :
    total (both N m l) (missing X Y) < 2 * threshold N := by
  have hg : good (small N m) := (ClassLift.good_others _ _).sub (filter_subset _ _)
  have hg' : good (small N l) := (ClassLift.good_others _ _).sub (filter_subset _ _)
  have h₁ : total (both N m l) (thin X) ≤ deficit N m X :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun p hp _ =>
      (range_share (hg p hp) (valid_thin X _ p hp)).1
  have h₂ : total (both N m l) (thin Y) ≤ deficit N l Y :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun p hp _ =>
      (range_share (hg' p hp) (valid_thin Y _ p hp)).1
  have h₃ := sum_le_sum fun p (hp : p ∈ both N m l) =>
    fraction (hg p (mem_inter.mp hp).1) X Y
  rw [sum_add_distrib] at h₃
  exact h₃.trans_lt (by rw [two_mul]; exact add_lt_add (h₁.trans_lt hx) (h₂.trans_lt hy))

theorem few {N m l : ℕ} {X Y : Finset ℕ}
    (hx : deficit N m X < threshold N) (hy : deficit N l Y < threshold N) (η : ℝ) :
    ((failures N m l X Y η).card:ℝ) * η < 2 * threshold N := by
  have hi : failures N m l X Y η ⊆ both N m l := filter_subset _ _
  have hg : good (small N m) := (ClassLift.good_others _ _).sub (filter_subset _ _)
  have h := sum_le_sum fun p (hp : p ∈ failures N m l X Y η) => (mem_filter.mp hp).2
  rw [sum_const,nsmul_eq_mul] at h
  refine h.trans_lt ((sum_le_sum_of_subset_of_nonneg hi ?_).trans_lt (union_bound hx hy))
  intro p hp _
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (hg p (mem_inter.mp hp).1).one_lt
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

theorem larger {X Y : Finset ℕ} {p r : ℕ} (hx : X ⊆ Y) (hp : p.Prime)
    (hr : r < p) (hr' : r ≠ 0) (hh : r ∉ thin X p) :
    (X.card:ℝ) < 4 * ((p:ℝ)-1) * size Y (p,r) := by
  have h : (X.card:ℝ) < 4 * ((p:ℝ)-1) * size X (p,r) :=
    lt_of_not_ge fun e => hh (mem_filter.mpr ⟨mem_range.mpr hr,hr',e⟩)
  have hs : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact h.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter (fun n => n % p = r) hx))) (by linarith))

theorem witness {N m l p : ℕ} {X Y : Finset ℕ} {η : ℝ} (hp : p ∈ both N m l)
    (he : p ∉ failures N m l X Y η) :
    ∃ R ⊆ range p, 0 ∉ R ∧ (R.card:ℝ) < η*((p:ℝ)-1) ∧
      ∀ r < p, r ≠ 0 → r ∉ R → ∀ X' Y' : Finset ℕ, X ⊆ X' → Y ⊆ Y' →
        (X.card:ℝ) < 4*((p:ℝ)-1)*size X' (p,r) ∧
        (Y.card:ℝ) < 4*((p:ℝ)-1)*size Y' (p,r) := by
  have hg : good (small N m) := (ClassLift.good_others _ _).sub (filter_subset _ _)
  have hpr := hg p (mem_inter.mp hp).1
  have h : share (missing X Y) p < η := lt_of_not_ge (fun h => he (mem_filter.mpr ⟨hp,h⟩))
  have ht : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
  have hx := valid_thin X {p} p (mem_singleton_self _)
  have hy := valid_thin Y {p} p (mem_singleton_self _)
  refine ⟨missing X Y p,union_subset hx.1 hy.1,fun e => (mem_union.mp e).elim hx.2 hy.2,
    (div_lt_iff₀ (by linarith : 0 < (p:ℝ)-1)).mp h,?_⟩
  intro r hr hr' hh X' Y' hx' hy'
  exact ⟨larger hx' hpr hr hr' (fun e => hh (mem_union_left _ e)),
    larger hy' hpr hr hr' (fun e => hh (mem_union_right _ e))⟩

end
end DeficitPair
