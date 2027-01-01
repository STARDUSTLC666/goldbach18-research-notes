import GoldbachSignalReadout

/-!
# Pair the tested difference against a fixed prime sample at large conductors
-/

namespace SignalCross
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection SignalProject SignalDecode SignalFree Restorable

variable {N : ℕ} [NeZero N]

def mixed (N : ℕ) [NeZero N] (b : Bool) (D A X : Finset ℕ) :=
  2 * ∑ χ ∈ above N b, (conj (test χ X) * wave D A χ).re

theorem formula (b : Bool) (D A : Finset ℕ) {X : Finset ℕ} (hx : X ⊆ points N) :
    mixed N b D A X = ∑ x ∈ X, output N b D A x := by
  have he (χ : DirichletCharacter ℂ N) :
      (conj (test χ X) * wave D A χ).re = ∑ x ∈ X, sample D A x χ := by
    have h := SignalMask.inner D A χ (mark X)
    rw [SignalProject.read X (fun p hp => ⟨(inside (hx hp)).1,(inside (hx hp)).2.1⟩)] at h
    unfold mark at h
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hx] at h
    exact h.symm
  unfold mixed output
  simp_rw [he]
  rw [sum_comm,← mul_sum]

theorem arbitrary {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : Bool, ∀ X : Finset ℕ, X ⊆ points N →
        |N.totient * (∑ x ∈ X, value N b D A x) - mixed N b D A X| * (log N)^k ≤
          2 * N.totient * (N:ℝ) := by
  filter_upwards [SignalDecode.total hc k] with N h
  intro hz D A hs ht b X hx
  rw [formula b D A hx,mul_sum,← sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => abs_nonneg _)))
    (pow_nonneg (log_natCast_nonneg N) k)).trans (h hz D A hs ht b)

omit [NeZero N] in
theorem even_sum {D A X : Finset ℕ} (hs : Shape N D A) (hx : X ⊆ pool N) :
    ∑ x ∈ X, value N false D A x = ((X ∩ free N D A).card:ℝ) := by
  rw [sum_congr rfl (fun x h => even_at_prime hs (hx h))]
  have he : X ∩ rest N D A = X ∩ free N D A := by
    ext p
    simp only [mem_inter,rest]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(mem_filter.mp (hx h.1)).1⟩⟩
  unfold mark
  rw [← sum_filter,filter_mem_eq_inter,he,sum_const,nsmul_eq_mul,mul_one]

theorem uniform {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X : Finset ℕ, X ⊆ pool N →
        |N.totient * ((X ∩ free N D A).card:ℝ) - mixed N false D A X| * (log N)^k ≤
          2 * N.totient * (N:ℝ) := by
  filter_upwards [arbitrary hc k] with N h
  intro hz D A hs ht X hx
  rw [← even_sum hs hx]
  exact h hz D A hs ht false X (hx.trans (filter_subset _ _))

def score (N : ℕ) [NeZero N] (D A : Finset ℕ) :=
  mixed N false D A (pool N) / (N.totient:ℝ)

theorem read_free {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      |((free N D A).card:ℝ) - score N D A| * (log N)^k ≤ 3*(N:ℝ) := by
  filter_upwards [uniform hc k,SignalReadout.small k] with N h hs
  intro hz D A hd ht
  have hp : 0 < (N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have he : pool N ∩ free N D A = rest N D A := by
    ext p
    exact ⟨fun hy => mem_inter.mpr ⟨(mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).1⟩,
      fun hy => mem_inter.mpr ⟨holds hd hy,(mem_inter.mp hy).1⟩⟩
  have hw := h hz D A hd ht (pool N) (Subset.rfl)
  rw [he] at hw
  have hx : |((rest N D A).card:ℝ) - score N D A| * (log N)^k ≤ 2*(N:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,score,
      mul_div_cancel₀ _ hp.ne']
    linarith only [hw]
  have hm : |((free N D A).card:ℝ) - (rest N D A).card| ≤ 2 * log N := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card (show rest N D A ⊆ free N D A from inter_subset_left))))]
    linarith only [outside hd]
  have hl := pow_nonneg (log_natCast_nonneg N) k
  linarith only [mul_le_mul_of_nonneg_right
    (abs_sub_le ((free N D A).card:ℝ) (rest N D A).card (score N D A)) hl,
    mul_le_mul_of_nonneg_right hm hl,hx,hs]

end
end SignalCross
