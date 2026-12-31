import GoldbachDeficitDensity

/-!
# A common range of primes and a bounded selection from a variable residue table
-/

namespace DeficitBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows DeficitMass DeficitDensity PrimeFamilies ExplicitCertificates

def ceiling (N : ℕ) := log N / (1024 * log (log N))
def small (N m : ℕ) := (usable N m).filter fun p : ℕ => log p ≤ ceiling N

theorem mem {N m p : ℕ} (hll : 1 ≤ log (log N)) :
    p ∈ small N m ↔ p.Prime ∧ ¬ p ∣ m ∧ (p:ℝ) ≤ exp (ceiling N) := by
  constructor
  · intro h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    obtain ⟨h,hd⟩ := mem_filter.mp h
    have hh := (Nat.mem_primesLE.mp h).2
    exact ⟨hh,hd,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr hh.pos)).mp hp⟩
  rintro ⟨hp,hd,h⟩
  have hx : ceiling N ≤ log N / 512 := div_le_div_of_nonneg_left
    (log_natCast_nonneg _) (by norm_num) (by linarith)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor
    (h.trans (exp_le_exp.mpr hx)),hp⟩,hd⟩,(Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr hp.pos)).mpr h⟩

theorem trim {P : Finset ℕ} {R : Table} (hg : good P) (hr : valid P R)
    {b : ℝ} (hb : 0 ≤ b) : ∃ J ⊆ P, min (total P R) b ≤ total J R ∧ total J R ≤ b+1 := by
  let W := P.powerset.filter fun J => total J R ≤ b+1
  have h₀ : ∅ ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [total]; linarith⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image W Finset.card ⟨∅,h₀⟩
  obtain ⟨hi,hμ⟩ := mem_filter.mp hj
  have hi' := mem_powerset.mp hi
  refine ⟨J,hi',?_,hμ⟩
  by_contra! hn
  obtain ⟨he,ht⟩ := lt_min_iff.mp hn
  have hs : ¬P ⊆ J := fun h => he.ne (congrArg (fun I => total I R) (Subset.antisymm hi' h))
  obtain ⟨p,hp,hpj⟩ := not_subset.mp hs
  have hh' : insert p J ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hi'),?_⟩
    rw [total,sum_insert hpj]
    unfold total at ht
    linarith only [ht,(range_share (hg p hp) (hr p hp)).2]
  have hx := hmax _ hh'
  rw [card_insert_of_notMem hpj] at hx
  omega

theorem cost {N m : ℕ} {B : Finset ℕ} {R : Table} (hll : 1 ≤ log (log N))
    (hL : 2048 * log (log N) ≤ log N) (hi : B ⊆ small N m) (h : valid B R)
    (hw : total B R ≤ 4 * log (log N) + 1) :
    charge B R ≤ 5 * log (cutoff N) := by
  have hp := zero_lt_one.trans_le hll
  have hb : good B := (ClassLift.good_others _ _).sub (hi.trans (filter_subset _ _))
  have hx := sum_le_sum fun p h' => mul_le_mul_of_nonneg_left
    (mem_filter.mp (hi h')).2 (range_share (hb p h') (h p h')).1
  rw [← sum_mul] at hx
  have ht := (ProductLevels.size hll hL).2.2.1
  have h₁ : total B R ≤ 5 * log (log N) := by linarith
  refine hx.trans ((mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ceiling N from
    div_nonneg (log_natCast_nonneg _) (by positivity))).trans ?_)
  rw [ceiling,show 5 * log (log N) * (log N / (1024 * log (log N))) =
    5 * (log N/1024) by field_simp]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

end
end DeficitBudget
