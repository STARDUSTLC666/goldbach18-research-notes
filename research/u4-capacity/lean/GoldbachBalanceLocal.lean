import GoldbachDeficitRemaining

/-!
# Triangular discrimination from the uniform distribution on nonzero residues
-/

namespace BalanceLocal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductScarce (size)

def units (p : ℕ) := (range p).erase 0
def avg (p : ℕ) (f : ℕ → ℝ) := (∑ r ∈ units p, f r) / ((p:ℝ)-1)
def target (p : ℕ) := ((p:ℝ)-1)⁻¹
def observed (U : Finset ℕ) (p r : ℕ) := size U (p,r) / U.card
def contrast (x y : ℝ) := (x-y)/(x+y)
def dist (x y : ℝ) := (x-y)^2/(x+y)
def raw (U : Finset ℕ) (p r : ℕ) := contrast (observed U p r) (target p)
def energy (U : Finset ℕ) (p : ℕ) :=
  ∑ r ∈ units p, dist (observed U p r) (target p)
def centered (U : Finset ℕ) (p r : ℕ) := raw U p r - avg p (raw U p)

theorem count {p : ℕ} (hp : p.Prime) : ((units p).card:ℝ) = (p:ℝ)-1 := by
  rw [units,card_erase_of_mem (mem_range.mpr hp.pos),card_range,Nat.cast_sub hp.pos,Nat.cast_one]

theorem gt {p : ℕ} (hp : p.Prime) : 0 < (p:ℝ)-1 :=
  sub_pos.mpr (by exact_mod_cast hp.one_lt)

theorem nn (U : Finset ℕ) (p r : ℕ) : 0 ≤ observed U p r := by
  unfold observed size
  positivity

theorem target_pos {p : ℕ} (hp : p.Prime) : 0 < target p := inv_pos.mpr (gt hp)

theorem abs_contrast {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : |contrast x y| ≤ 1 := by
  have h := add_pos_of_nonneg_of_pos hx hy
  rw [contrast,abs_div,abs_of_pos h,div_le_one h,abs_le]
  constructor <;> linarith

theorem raw_le {p : ℕ} (hp : p.Prime) (U : Finset ℕ) (r : ℕ) : |raw U p r| ≤ 1 :=
  abs_contrast (nn U p r) (target_pos hp)

theorem avg_le {p : ℕ} (hp : p.Prime) (U : Finset ℕ) : |avg p (raw U p)| ≤ 1 := by
  rw [avg,abs_div,abs_of_pos (gt hp),div_le_one (gt hp)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => raw_le hp U r).trans ?_)
  rw [sum_const,nsmul_eq_mul,count hp,mul_one]

theorem size_bound {p : ℕ} (hp : p.Prime) (U : Finset ℕ) (r : ℕ) :
    |centered U p r| ≤ 2 := by
  exact (abs_sub _ _).trans (by linarith only [raw_le hp U r,avg_le hp U])

theorem energy_nn {p : ℕ} (hp : p.Prime) (U : Finset ℕ) : 0 ≤ energy U p :=
  sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (add_nonneg (nn U p r) (target_pos hp).le)

theorem dual (x y : ℝ) : (x-y)*contrast x y = dist x y := by
  rw [contrast,dist,← mul_div_assoc,sq]

theorem square_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y*(contrast x y)^2 ≤ dist x y := by
  have h := add_pos_of_nonneg_of_pos hx hy
  refine (mul_le_mul_of_nonneg_right (show y ≤ x+y by linarith) (sq_nonneg (contrast x y))).trans_eq ?_
  unfold contrast dist
  field_simp

end
end BalanceLocal
