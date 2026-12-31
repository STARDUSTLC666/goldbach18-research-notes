import GoldbachProductCount

/-!
# Removing the restriction on the total density of excluded residues
-/

namespace ProductLimit
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductWeights ProductCosts ProductException ProductCount
  DivisorMoments

theorem restrict {P : Finset ℕ} {R : Table} (hv : valid P R)
    {b : ℝ} (hb : 0 ≤ b) (hh : b < mass P R) :
    ∃ J ⊆ P, b-1 < mass J R ∧ mass J R ≤ b := by
  let W := P.powerset.filter fun J => mass J R ≤ b
  have h₀ : ∅ ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [mass]⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image W Finset.card ⟨∅,h₀⟩
  obtain ⟨hi,hμ⟩ := mem_filter.mp hj
  have hi' := mem_powerset.mp hi
  refine ⟨J,hi',?_,hμ⟩
  by_contra! hn
  have hs : ¬P ⊆ J := fun h => hh.not_ge ((Subset.antisymm h hi').symm ▸ hμ)
  obtain ⟨p,hp,hpj⟩ := not_subset.mp hs
  have hh' : insert p J ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hi'),?_⟩
    rw [mass,sum_insert hpj]
    unfold mass at hn
    linarith only [hn,(rate (hv.1 p hp).pos (hv.2 p hp)).2]
  have ht := hmax _ hh'
  rw [card_insert_of_notMem hpj] at ht
  omega

theorem cheap {N : ℕ} {P : Finset ℕ} {R : Table} (hv : valid P R)
    (hl : 1 ≤ log N) (hμ : 4*log (log N) ≤ mass P R) :
    volume N * density P R ≤ SliceTail.err N := by
  have hp := zero_lt_one.trans_le hl
  have h : density P R ≤ ((log N)^4)⁻¹ := by
    refine (AvoidSieve.chance (fun p h => ⟨(hv.1 p h).pos,hv.2 p h⟩)).trans ?_
    rw [exp_neg,← exp_log (pow_pos hp 4),log_pow]
    exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr (by push_cast; exact hμ))
  have h₁ : 0 ≤ volume N := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg hl)) hp.le
  have h₂ : volume N ≤ N := by
    rw [volume,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by linarith only [log_le_sub_one_of_pos hp])
      (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left h h₁).trans
    ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (div_eq_mul_inv _ _).symm)

def allowance (C : ℝ) := 2 * factor C + 20

theorem nonnegative {C : ℝ} (hc : 0 ≤ C) : 0 ≤ allowance C := by
  unfold allowance factor
  positivity

theorem without_mass {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ T : Finset ℕ, T ⊆ D ∨ T ⊆ A → ∀ d < N, d ∉ exceptional C N A →
    ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 → tau m ≤ (log N)^22 → row m d T →
    ∀ z : ℕ, 1 < z → z^2 ≤ level N → ∀ P R, valid P R → m.Coprime (value P) →
    2 * load P R ≤ log z → (∀ n ∈ T, avoids P R n) →
    (T.card:ℝ) ≤ (2 * factor C * volume N * density P R + allowance C * SliceTail.err N) / m := by
  filter_upwards [through hc,ProfileSquares.asymptotics] with N h hN
  intro D A hs ht T hT d hd hgood m hm hx hτ hr z hz hz' P R hv hcop hb ha
  have hw := h D A hs ht T hT d hd hgood m hm hx hτ hr z hz hz'
  have hh := hN.2.2.1
  have hf : 0 ≤ 2 * factor C := by unfold factor; positivity
  have he : 0 ≤ SliceTail.err N := by
    have := zero_lt_one.trans_le hN.2.1
    unfold SliceTail.err
    positivity
  rcases le_or_gt (mass P R) (5*log (log N)) with hμ|hμ
  · refine (hw P R hv hcop hμ hb ha).trans (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ he)) (Nat.cast_nonneg _))
    exact le_add_of_nonneg_left hf
  obtain ⟨J,hj,hlo,hhi⟩ := restrict hv (by linarith) hμ
  have hv' : valid J R := ⟨hv.1.sub hj,fun _ h => hv.2 _ (hj h)⟩
  have hb' : load J R ≤ load P R := sum_le_sum_of_subset_of_nonneg hj
    (fun p hp _ => mul_nonneg (log_natCast_nonneg _) (rate (hv.1 p hp).pos (hv.2 p hp)).1)
  have hw' := hw J R hv' (Nat.Coprime.of_dvd_right (value_dvd hj) hcop)
    hhi (by linarith) (fun n hn p hp => ha n hn p (hj hp))
  have hsmall := cheap hv' hN.2.1 (by linarith)
  have hpos := mul_nonneg (price_nonneg hc hN.2.1) (density_nonneg hv)
  refine hw'.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left hsmall hf,hpos]

end
end ProductLimit
