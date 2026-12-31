import GoldbachEmpirical

/-!
# Maximizing the empirical bound for bounded nonnegative prime weights

The best coordinate is zero below the reference frequency and the logarithm
of the frequency ratio above it, clipped at B.
-/

namespace Empirical
open Filter Finset Real SwapAveraging CharacterTransfer PrimeTilt CleanRows PairedAsymptotic
open scoped Classical
noncomputable section

def clip (B y : ℝ) := if y ≤ 1 then 0 else min B (log y)
def best (B : ℝ) (N : ℕ) (U : Finset ℕ) (p : ℕ) :=
  clip B (freq N U p * ((p:ℝ)-1))
def gain (B : ℝ) (N : ℕ) (U : Finset ℕ) := score N U (best B N U)

theorem feasible {B : ℝ} (hb : 0 ≤ B) (N : ℕ) (U : Finset ℕ) :
    bounded N B (best B N U) := by
  intro p _
  unfold best clip
  split
  · exact ⟨le_rfl,hb⟩
  rename_i h
  exact ⟨le_min hb (Real.log_nonneg (le_of_not_ge h)),min_le_left _ _⟩

theorem support (z w : ℝ) : exp w * (z-w) ≤ exp z - exp w := by
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-w)) (exp_pos w).le
  rw [← Real.exp_add,add_sub_cancel] at ht
  linarith only [ht]

theorem coordinate {B z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) B) (y : ℝ) :
    y * (z - clip B y) ≤ exp z - exp (clip B y) := by
  unfold clip
  split
  · rename_i hy
    refine le_trans ?_ (support z 0)
    rw [Real.exp_zero]
    exact mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hz.1)
  rename_i h
  have hy := zero_lt_one.trans (lt_of_not_ge h)
  rcases le_total B (log y) with hb|hb
  · rw [min_eq_left hb]
    exact (mul_le_mul_of_nonpos_right ((Real.le_log_iff_exp_le hy).mp hb)
      (sub_nonpos.mpr hz.2)).trans (support _ _)
  rw [min_eq_right hb]
  have hh := support z (log y)
  rw [Real.exp_log hy] at hh ⊢
  exact hh

theorem maximize {B : ℝ} {N : ℕ} {b : ℕ → ℝ} (U : Finset ℕ) (hb : bounded N B b) :
    score N U b ≤ gain B N U := by
  refine sum_le_sum fun p hp => ?_
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have hc := coordinate (hb p hp) (freq N U p * ((p:ℝ)-1))
  unfold localScore best
  field_simp
  linarith only [hc]

theorem optimal {C B : ℝ} (hc : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U ⊆ D ∪ A, (U.card:ℝ) * exp (gain B N U) ≤ K * volume N ∧
      ∀ b : ℕ → ℝ, bounded N B b → score N U b ≤ gain B N U := by
  obtain ⟨K,hK,h⟩ := adaptive hc hB
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hn
  intro he D A hs ht U hu
  exact ⟨hn he D A hs ht U hu _ (feasible hB N U),fun _ hb => maximize U hb⟩

end
end Empirical
