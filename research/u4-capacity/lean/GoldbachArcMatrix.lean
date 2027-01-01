import GoldbachArcGram

/-!
# A uniform two-sided estimate for the smoothed odd energy
-/

namespace ArcMatrix
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcGram ArcKernel ArcBudget ProfileDivisors MaskCapacity OrbitSquare

theorem error_bound {H : ℕ} {B E : ℝ} {f : ℕ → ℕ → ℝ} (hb : 0 ≤ B)
    (hd : ∀ i, f i i = E)
    (hf : ∀ i ∈ range H, ∀ j ∈ range H, i ≠ j → |f i j| ≤ B) :
    |(∑ i ∈ range H, ∑ j ∈ range H, f i j) - H * E| ≤ (H:ℝ)^2 * B := by
  have hi (i : ℕ) (hi : i ∈ range H) : |(∑ j ∈ range H, f i j) - E| ≤ (H:ℝ)*B := by
    have he : (∑ j ∈ range H, if i=j then E else 0) = E := by simp [hi]
    have ha : ∀ j ∈ range H, |f i j - (if i=j then E else 0)| ≤ B := by
      intro j hj
      by_cases hh : i=j
      · subst j
        simpa [hd] using hb
      simpa [hh] using hf i hi j hj hh
    have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ha)
    rwa [sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul] at hh
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hi)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul] at hh
  exact hh.trans_eq (by ring)

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q →
      ∀ H : ℕ, (∀ j ∈ range H, 2^j ≤ level N ^ 3) → ∀ z : ℂ, ‖z‖ = 1 →
      |total q D A z H - H * unweighted q D A| ≤ (H:ℝ)^2 * (factor C*N*base N) := by
  filter_upwards [ArcBudget.uniform hc,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht q hz hq ho H hh z hZ
  have ha (i j : ℕ) (hj : j ∈ range H) (hl : i < j) :
      |cell q D A z i j| ≤ factor C*N*base N := by
    have hj' : j-i ∈ range H := mem_range.mpr ((Nat.sub_le j i).trans_lt (mem_range.mp hj))
    have he := h D A hs ht q hz hq ho _ (Nat.sub_pos_of_lt hl) (hh _ hj')
    exact (upper ho D A hZ hl.le).trans he
  rw [ArcGram.expand]
  have hn' := mul_nonneg (mul_nonneg (pos hc).le (Nat.cast_nonneg (α:=ℝ) N)) (base_nonneg hn.2.1)
  refine error_bound hn' (diagonal ho D A hZ) ?_
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact ha i j hj hl
  rw [symmetric q D A z i j]
  exact ha j i hi hl

end
end ArcMatrix
