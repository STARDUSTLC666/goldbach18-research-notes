import GoldbachBalanceRow

/-!
# One common exceptional set for every subfamily and modulus
-/

namespace BalanceClean
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitClean DeficitFull DeficitRow BalanceLevels BalanceTune

def clean (C : ℝ) (N : ℕ) (A U : Finset ℕ) := U \ omitted C N A
def weight (C : ℝ) (N : ℕ) (A : Finset ℕ) (m : ℕ) (U : Finset ℕ) :=
  score N m (clean C N A U)
def coeff (C : ℝ) := 4 * ProductJoint.coeff C + 20

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < coeff C := by
  unfold coeff ProductJoint.coeff ProductCosts.factor
  positivity

theorem simplify {N m : ℕ} (h : Ready N) (hm : 1 ≤ m) (C : ℝ) :
    4 * DeficitRow.price C N m + 20 * (SliceTail.err N / m) ≤
      coeff C * CapacityUpper.sizeScale N / m.totient := by
  have hφ : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hp := zero_lt_one.trans_le h.hl
  have he : 0 ≤ SliceTail.err N := by unfold SliceTail.err; positivity
  have hl := (le_mul_of_one_le_left he (one_le_pow₀ (n:=2) h.hl)).trans
    (DeficitRate.scales h.hl h.hll).1
  have hh := (div_le_div_of_nonneg_left he hφ (Nat.cast_le.mpr (Nat.totient_le m))).trans
    (div_le_div_of_nonneg_right hl hφ.le)
  rw [coeff,add_mul,add_div,DeficitRow.price]
  exact (add_le_add (le_refl (4 * (ProductJoint.coeff C * CapacityUpper.sizeScale N / m.totient))) (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 20))).trans_eq (by ring)

theorem row {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ∀ r, (∀ n ∈ U, n % m = r) →
      U.card * weight C N A m U ≤ coeff C * CapacityUpper.sizeScale N / m.totient +
        log N * debris C N A U := by
  filter_upwards [eventually_ready,BalanceRow.row hc,DeficitClean.rough hc] with N h hh hu
  intro D A hs ht U hU m hm r hr
  let T := clean C N A U
  have h₁ : T.card * score N m T ≤ coeff C * CapacityUpper.sizeScale N / m.totient := by
    rcases eq_empty_or_nonempty T with he|⟨d,hd⟩
    · rw [he,card_empty,Nat.cast_zero,zero_mul]
      have := positive hc
      have := zero_lt_one.trans_le h.hl
      have := zero_lt_one.trans_le h.hll
      unfold CapacityUpper.sizeScale
      positivity
    have hf' : T ⊆ U := sdiff_subset
    have hd' := hf' hd
    have hd₁ : d < N := hU.elim (fun hu => (hs.1 _ (hu hd')).2)
      (fun hu => (hs.2.1 _ (hu hd')).2.1)
    have hd₂ : d ∉ ProductException.exceptional C N A := fun he =>
      (mem_sdiff.mp hd).2 (mem_union_left _ (mem_union_left _ he))
    exact (hh D A hs ht T (hU.imp (hf'.trans ·) (hf'.trans ·)) (hu D A hs U hU)
      d hd₁ hd₂ m hm (fun n hn => (hr n (hf' hn)).trans (hr d hd').symm)).trans
      (simplify h hm.1 C)
  have h₂ : (T.card:ℝ) + debris C N A U = U.card := by
    unfold T clean debris
    exact_mod_cast card_sdiff_add_card_inter U (omitted C N A)
  have h₃ := mul_le_mul_of_nonneg_right (bounds h m T).2
    (show 0 ≤ debris C N A U by unfold debris; positivity)
  change U.card * score N m T ≤ _
  rw [← h₂,add_mul,mul_comm (debris _ _ _ _)]
  exact add_le_add h₁ h₃

end
end BalanceClean
