import GoldbachTileCompare

/-!
# Trim atypical coefficients and any additional list of exceptional tests
-/

namespace TileCut
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts TileAverage TileCompare OrbitOdd

abbrev Lists (p : ℕ) := Table → Finset (DirichletCharacter ℂ p)

def sparse (p : ℕ) (T : Finset Table) (d : ℝ) (S : Lists p) :=
  d^2 * (∑ b ∈ T, ((S b).card:ℝ)) ≤ p*T.card

def keep {p : ℕ} (m : ℕ) (d : ℝ) (F G : Blocks) (S : Lists p)
    (b : Table) (χ : DirichletCharacter ℂ p) :=
  χ ∉ S b ∧ m < d * val F G b χ ∧ val F G b χ < d*m

def selected {p : ℕ} [NeZero p] (m : ℕ) (d : ℝ) (F G : Blocks) (S : Lists p) (b : Table) :=
  (oddSet p).filter (keep m d F G S b)

def rest {p : ℕ} [NeZero p] (m : ℕ) (d : ℝ) (T : Finset Table)
    (F G : Blocks) (S : Lists p) :=
  2 * ∑ b ∈ T, ∑ χ ∈ selected m d F G S b, val F G b χ

variable {m p : ℕ} {T : Finset Table} {F G : Blocks} {d : ℝ} {S : Lists p}

theorem odd_bound (p : ℕ) [NeZero p] : ((oddSet p).card:ℝ) ≤ p := by
  have h := card_le_univ (oddSet p)
  rw [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h
  exact Nat.cast_le.mpr (h.trans (Nat.totient_le _))

theorem point [NeZero p] (_hd : 0 < d) (m : ℕ) (F G : Blocks) (S : Lists p)
    (b : Table) (χ : DirichletCharacter ℂ p) :
    d*m*(val F G b χ - if keep m d F G S b χ then val F G b χ else 0) ≤
      (m:ℝ)^2 + val F G b χ ^ 2 + (if χ ∈ S b then (1:ℝ) else (0:ℝ))*(d*m)^2 := by
  have hv : 0 ≤ val F G b χ := sq_nonneg _
  by_cases h : keep m d F G S b χ
  · rw [ite_eq_left h,sub_self,mul_zero]
    split <;> positivity
  rw [ite_eq_right h,sub_zero]
  by_cases he : χ ∈ S b
  · rw [ite_eq_left he,one_mul]
    nlinarith only [sq_nonneg (d*m-val F G b χ),sq_nonneg (m:ℝ),
      sq_nonneg (d*m),sq_nonneg (val F G b χ)]
  rw [ite_eq_right he,zero_mul,add_zero]
  by_cases ha : m < d * val F G b χ
  · have ht := not_lt.mp fun ht => h ⟨he,ha,ht⟩
    linarith only [mul_le_mul_of_nonneg_right ht hv,sq_nonneg (m:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left (not_lt.mp ha) (Nat.cast_nonneg (α:=ℝ) m),
    sq_nonneg (val F G b χ)]

theorem one [NeZero p] (hd : 0 < d) (m : ℕ) (F G : Blocks) (S : Lists p) (b : Table) :
    d*m*((∑ χ ∈ oddSet p, val F G b χ) - ∑ χ ∈ selected m d F G S b, val F G b χ) ≤
      p*(m:ℝ)^2 + (∑ χ ∈ oddSet p, val F G b χ ^ 2) + (S b).card * (d*m)^2 := by
  have h := sum_le_sum (s:=oddSet p) fun χ _ => point hd m F G S b χ
  rw [← mul_sum,sum_sub_distrib,← sum_filter,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,← sum_mul,sum_ite_mem (oddSet p) (S b) (fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one] at h
  have hu : oddSet p ∩ S b ⊆ S b := inter_subset_right
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (odd_bound p) (sq_nonneg _)) le_rfl)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) (sq_nonneg _)))

theorem less [NeZero p] (m : ℕ) (d : ℝ) (T : Finset Table) (F G : Blocks) (S : Lists p) :
    rest m d T F G S ≤ total p T F G := by
  unfold total OrbitSquare.unweighted rest TileAverage.val
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by norm_num)

end
end TileCut
