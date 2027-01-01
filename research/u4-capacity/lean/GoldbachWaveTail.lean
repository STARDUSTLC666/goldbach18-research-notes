import GoldbachWaveSquares

/-!
# A single exceptional set for three sharp sector estimates
-/

namespace WaveTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WavePair WaveSquares MaskCapacity ZMod ArcDisk

variable {q : ℕ} [NeZero q]

def bad (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (δ b : ℝ) :=
  univ.filter fun t : ZMod q.totient => b^2 < joint q D A (z*stdAddChar t) δ

theorem count {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), sqrt N < q → q ≤ N → Odd q → ∀ z : ℂ, ‖z‖ = 1 → ∀ δ b : ℝ,
      ((bad q D A z δ b).card:ℝ)*b^2 ≤
        q.totient * (4*WavePair.error C) * (N * base N)^2 := by
  filter_upwards [variance hc] with N h
  intro D A hs ht q hz hl hq ho z hZ δ b
  refine le_trans ?_ (h D A hs ht q hz hl hq ho z hZ δ)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (bad q D A z δ b))
    (fun _ _ _ => by unfold joint;positivity))
  exact sum_le_sum fun _ h => (mem_filter.mp h).2.le

theorem regular {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) {b : ℝ} (hb : 0 ≤ b)
    {z : ℂ} {δ : ℝ} {t : ZMod q.totient} (ht : t ∉ bad q D A z δ b) :
    let p := z*stdAddChar t
    |localEnergy q D A p δ - 4*((disk q p δ).card:ℝ)*D.card| ≤ 2*b ∧
    |localEnergy q ∅ A p δ - localEnergy q ∅ D p δ| ≤ 2*b ∧
    ‖2*(∑ χ ∈ disk q p δ, conj (test χ D)*test χ A)‖ ≤ b := by
  intro p
  have he : joint q D A p δ ≤ b^2 := not_lt.mp fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨h₁,h₂⟩ := bounds (q:=q) hs p δ
  refine ⟨?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← WaveSquares.gap]
    linarith only [h₁,he]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← imbalance]
    linarith only [h₂,he,sq_nonneg b]
  rw [← mixed A D (OrbitSquare.disjoint hs).symm]
  apply le_of_sq_le_sq _ hb
  unfold joint at he
  linarith only [he,sq_nonneg ‖excess q A A p δ‖,sq_nonneg ‖excess q D D p δ‖,
    sq_nonneg ‖excess q D A p δ‖]

end
end WaveTail
