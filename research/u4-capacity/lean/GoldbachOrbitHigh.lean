import GoldbachOrbitSum

/-!
# Remove the tested conductors from an arbitrary subfamily uniformly
-/

namespace OrbitHigh
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open SignalProject SignalBudget TraceReflection OrbitSum
variable {N : ℕ} [NeZero N]

def cut (b : Bool) (T : Finset (DirichletCharacter ℂ N)) (D A : Finset ℕ) :=
  total b (T \ lowerSet N) D A

def moment (b : Bool) (T : Finset (DirichletCharacter ℂ N)) (D A : Finset ℕ) :=
  cut b T D A / (N.totient:ℝ)

theorem exact_univ (b : Bool) (D A : Finset ℕ) :
    moment (N:=N) b univ D A = SignalEstimate.correlation N D A b := by
  have he : ((univ : Finset (DirichletCharacter ℂ N)) \ lowerSet N).filter (mode b) =
      SignalDecode.above N b := by
    ext χ
    simp only [SignalDecode.above,mem_filter,Finset.mem_sdiff]
    tauto
  rw [moment,cut,total,he]
  rfl

theorem negligible {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ T : Finset (DirichletCharacter ℂ N), T ⊆ lowerSet N →
      |∑ χ ∈ T, row N D A χ| * (log N)^k ≤ N.totient * (N:ℝ) := by
  filter_upwards [SignalBudget.energy hc (k*2)] with N h
  intro hz D A hs ht T hT
  have hv : ∀ x ∈ points N, |mark (original N) x| ≤ 1 := by
    intro x _
    unfold mark
    split <;> norm_num
  have hw := SignalMask.weak (h hz D A hs ht) T hT _ hv
  have hu (p : ℕ) (hp : p ∈ original N) : 0 < p ∧ p < N :=
    ⟨(mem_filter.mp hp).2.pos,(mem_Ioo.mp (mem_filter.mp hp).1).2⟩
  simp_rw [mul_sum] at hw
  rw [sum_comm] at hw
  simp_rw [SignalMask.inner,SignalProject.read (original N) hu] at hw
  exact hw

theorem remove {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : Bool, ∀ T : Finset (DirichletCharacter ℂ N),
      |total b T D A - cut b T D A| ≤ 2 * N.totient * ((N:ℝ)/(log N)^4) := by
  filter_upwards [negligible hc 4,SignalEstimate.unit_bound] with N h hu
  intro hz D A hs ht b T
  let S := T.filter (mode b)
  have he : (T \ lowerSet N).filter (mode b) = S \ (S ∩ lowerSet N) := by
    ext χ
    simp only [S,mem_filter,Finset.mem_sdiff,mem_inter]
    tauto
  have hh := sum_sdiff (f:=row N D A) (inter_subset_left (s₁:=S) (s₂:=lowerSet N))
  have hf := h hz D A hs ht _ (show S ∩ lowerSet N ⊆ lowerSet N from inter_subset_right)
  have hx : total b T D A - cut b T D A = 2 * ∑ χ ∈ S ∩ lowerSet N, row N D A χ := by
    rw [cut,total,total,he]
    change 2 * ∑ χ ∈ S, row N D A χ - _ = _
    linarith only [hh]
  rw [hx,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hu.1 4)).mpr hf) (by norm_num)

end
end OrbitHigh
