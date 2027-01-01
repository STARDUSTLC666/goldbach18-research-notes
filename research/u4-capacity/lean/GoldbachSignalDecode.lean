import GoldbachSignalMask

/-!
# Reconstruct either parity of the change using only conductors above the tested range
-/

namespace SignalDecode
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection SignalProject SignalBudget SignalMask
variable {N : ℕ} [NeZero N]

def above (N : ℕ) [NeZero N] (b : Bool) :=
  (univ.filter (mode (N:=N) b)) \ lowerSet N

theorem member {b : Bool} {χ : DirichletCharacter ℂ N} :
    χ ∈ above N b ↔ mode b χ ∧ √N < (χ.conductor:ℝ) := by
  simp [above,lowerSet]

def output (N : ℕ) [NeZero N] (b : Bool) (D A : Finset ℕ) (x : ℕ) :=
  2 * ∑ χ ∈ above N b, sample D A x χ

def value (N : ℕ) (b : Bool) (D A : Finset ℕ) (x : ℕ) :=
  changeAt D A x + SignalProject.sign b * changeAt D A (N-x)

def errorAt (N : ℕ) [NeZero N] (b : Bool) (D A : Finset ℕ) (x : ℕ) :=
  N.totient * value N b D A x - output N b D A x

theorem residual {D A : Finset ℕ} (hs : Shape N D A) {x : ℕ} (hx : x ∈ points N)
    (b : Bool) :
    errorAt N b D A x = 2 * ∑ χ ∈ (lowerSet N).filter (mode b), sample D A x χ := by
  have hi : (lowerSet N).filter (mode b) ⊆ univ.filter (mode b) :=
    filter_subset_filter _ (subset_univ _)
  have he : univ.filter (mode (N:=N) b) \ (lowerSet N).filter (mode b) = above N b := by
    ext χ
    simp only [above,Finset.mem_sdiff,mem_filter,mem_univ,true_and]
    tauto
  have ha := sum_sdiff (f:=sample D A x) hi
  rw [he] at ha
  rw [errorAt,value,output,← projection hs hx b,← ha]
  ring

theorem total {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : Bool, (∑ x ∈ points N, |errorAt N b D A x|) * (log N)^k ≤
        2 * N.totient * (N:ℝ) := by
  filter_upwards [energy hc (k*2)] with N h
  intro hz D A hs ht b
  let w : ℕ → ℝ := fun x => if 0 ≤ errorAt N b D A x then 1 else -1
  have hw : ∀ x ∈ points N, |w x| ≤ 1 := by
    intro x _
    unfold w
    split <;> simp
  have he (x : ℕ) (hx : x ∈ points N) :
      |errorAt N b D A x| = 2 * (w x * ∑ χ ∈ (lowerSet N).filter (mode b), sample D A x χ) := by
    have h₁ : |errorAt N b D A x| = w x * errorAt N b D A x := by
      unfold w
      split
      next ha => rw [abs_of_nonneg ha,one_mul]
      next ha => rw [abs_of_neg (lt_of_not_ge ha),neg_one_mul]
    rw [h₁,residual hs hx b]
    ring
  have h₂ := SignalMask.weak (h hz D A hs ht) _ (filter_subset (mode b) _) w hw
  rw [sum_congr rfl he,← mul_sum]
  linarith only [(mul_le_mul_of_nonneg_right (le_abs_self _)
    (pow_nonneg (log_natCast_nonneg N) k)).trans h₂]

def errors (N : ℕ) [NeZero N] (b : Bool) (D A : Finset ℕ) :=
  (points N).filter fun x => (N.totient:ℝ)/2 ≤ |errorAt N b D A x|

theorem count {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : Bool, (errors N b D A).card * (log N)^k ≤ 4 * (N:ℝ) := by
  filter_upwards [total hc k] with N h
  intro hz D A hs ht b
  have hv (x : ℕ) (hx : x ∈ errors N b D A) :
      (N.totient:ℝ)/2 ≤ |errorAt N b D A x| := (mem_filter.mp hx).2
  have hw := (sum_le_sum hv).trans (sum_le_sum_of_subset_of_nonneg
    (show errors N b D A ⊆ points N from filter_subset _ _) (fun _ _ _ => abs_nonneg _))
  rw [sum_const,nsmul_eq_mul] at hw
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N)) :
    0 < (N.totient:ℝ))
  linarith only [(mul_le_mul_of_nonneg_right hw
    (pow_nonneg (log_natCast_nonneg N) k)).trans (h hz D A hs ht b)]

end
end SignalDecode
