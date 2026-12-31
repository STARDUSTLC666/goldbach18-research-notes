import GoldbachProductMoment

/-!
# Finite interval fourth moments in every coprime residue class
-/

namespace ProductWindow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductWeights ProductSum ProductTransfer ProductSeries

def weight (P : Finset ℕ) (R : Table) (z m r : ℕ) : ℕ → ℝ :=
  onRow m r (fun n => (linear P R z n)^2)

theorem nonneg (P : Finset ℕ) (R : Table) (z m r n : ℕ) : 0 ≤ weight P R z m r n := by
  unfold weight onRow
  split
  · exact sq_nonneg _
  exact le_rfl

theorem average {P : Finset ℕ} {R : Table} {m r : ℕ} (h : valid P R) (hm : 1 ≤ m)
    (hr : r < m) (hc : m.Coprime (value P)) (z : ℕ) :
    mean (m*value P) (weight P R z m r) = density P R * share P R z / m := by
  have hx : PeriodicAt (value P) (fun n => (linear P R z n)^2) :=
    fun _ _ e => congrArg (· ^ 2) (all_periodic P R z _ _ e)
  rw [weight,row_mean h.1.pos hm hr hc hx,second h]

theorem squares {P : Finset ℕ} {R : Table} {m r : ℕ} (h : valid P R) (hm : 1 ≤ m)
    (hr : r < m) (hc : m.Coprime (value P)) (N z : ℕ) :
    ∑ n ∈ range N, (weight P R z m r n)^2 ≤
      N * (exp (15 * mass P R) / m) + (m:ℝ)*(z:ℝ)^8 := by
  let f := fun n => ((linear P R z n)^2)^2
  have hf : PeriodicAt (value P) f := by
    intro a b e
    unfold f
    rw [all_periodic P R z a b e]
  have ht := on_row (square (square (short h z))) hm r
  have he : (fun n => (weight P R z m r n)^2) = onRow m r f := by
    funext n
    unfold weight onRow f
    split <;> simp
  have hi := interval ht (Nat.mul_pos hm h.1.pos) N (p:=1) (fun _ _ _ => Nat.coprime_one_left _)
  change (∑ n ∈ range N, (onRow m r f) (1*n)) ≤
    N * mean (m*value P) (onRow m r f) + _ at hi
  simp only [one_mul] at hi
  rw [row_mean h.1.pos hm hr hc hf] at hi
  simp_rw [show ∀ n, (weight P R z m r n)^2 = onRow m r f n from fun n => congrFun he n]
  refine hi.trans (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (ProductMoment.bound h z) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) ?_)
  push_cast
  exact le_of_eq (by ring)

theorem fourth {P : Finset ℕ} {R : Table} {m r N z : ℕ} (h : valid P R) (hm : 1 ≤ m)
    (hr : r < m) (hc : m.Coprime (value P)) (hl : 1 ≤ log N)
    (hμ : mass P R ≤ 5 * log (log N)) (h₁ : (m:ℝ) ≤ (level N:ℝ)^2)
    (h₂ : (z:ℝ)^2 ≤ level N) (hn : 1 ≤ N) :
    ∑ n ∈ range N, (weight P R z m r n)^2 ≤ 2 * N * (log N)^75 / m := by
  have hp := zero_lt_one.trans_le hl
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh : exp (15 * mass P R) ≤ (log N)^75 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    push_cast
    linarith only [hμ]
  have he : (m:ℝ) * (z:ℝ)^8 ≤ (N:ℝ) / m := by
    rw [le_div_iff₀ hm']
    calc
      _ = (m:ℝ)^2 * ((z:ℝ)^2)^4 := by ring
      _ ≤ ((level N:ℝ)^2)^2 * (level N:ℝ)^4 := by gcongr
      _ = (level N:ℝ)^8 := by ring
      _ ≤ sqrt N := level_power hn
      _ ≤ (N:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀
        (by exact_mod_cast hn) (by decide)⟩
  refine (squares h hm hr hc N z).trans ?_
  have hv : (N:ℝ)/m ≤ N * (log N)^75 / m :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hl)) hm'.le
  refine (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hm'.le)
    (Nat.cast_nonneg _)) (he.trans hv)).trans_eq ?_
  ring

end
end ProductWindow
