import GoldbachRareShared

/-!
# A fractional covering criterion at the pointwise U4 scale
-/

namespace RareCover
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareShift ClassParameters FreeMain MaskCapacity BalanceLevels

def budget (J : ℝ) (N : ℕ) (Y : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ y ∈ Y, 1 ≤ y ∧ Even y ∧ 0 ≤ w y) ∧
    ∑ y ∈ Y, w y * P y ≤ J * log (log N)

def overlap (N : ℕ) (A Y : Finset ℕ) (w : ℕ → ℝ) (x : ℕ) :=
  ∑ y ∈ Y, if contact N y A x then w y else 0

def unpaid (N : ℕ) (A U Y : Finset ℕ) (w : ℕ → ℝ) :=
  U.filter fun x => overlap N A Y w x < 1

theorem bill {C J : ℝ} {N : ℕ} {Y : Finset ℕ} {w : ℕ → ℝ}
    (hc : 0 ≤ C) (hn : Ready N) (hb : budget J N Y w) :
    ∑ y ∈ Y, w y * expense C N y ≤ (coeff C + 21) * J * scale N := by
  have hl := zero_lt_one.trans_le hn.hl
  have ht := base_nonneg hn.hl
  have he : SliceTail.err N ≤ base N := by
    have hh := one_le_mul_of_one_le_of_one_le hn.hll hn.hl
    unfold SliceTail.err base
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)]
  have hf := coeff_pos hc
  calc
    _ ≤ ∑ y ∈ Y, (coeff C + 21) * base N * (w y * P y) := by
      refine sum_le_sum fun y hy => ?_
      have h₁ := he.trans (le_mul_of_one_le_right ht (ClassParameters.one y))
      rw [expense,← mul_assoc,mul_right_comm _ (w y),mul_comm _ (w y)]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₁]) (hb.1 _ hy).2.2
    _ ≤ (coeff C + 21) * base N * (J * log (log N)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hb.2 (by positivity)
    _ = _ := by rw [← base_scale]; ring

theorem fractional {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
    ∀ (J : ℝ) (Y : Finset ℕ) (w : ℕ → ℝ), budget J N Y w →
      (U.card:ℝ) ≤ (unpaid N A U Y w).card + (coeff C + 21) * J * scale N := by
  filter_upwards [estimate hc,eventually_ready] with N h hn
  intro D A hs ht U hu J Y w hb
  have h₀ (x : ℕ) : 0 ≤ overlap N A Y w x :=
    sum_nonneg fun y hy => by split; exact (hb.1 y hy).2.2; exact le_rfl
  have h₁ : ∑ _x ∈ U, (1:ℝ) ≤
      ∑ x ∈ U, ((if overlap N A Y w x < 1 then 1 else 0) + overlap N A Y w x) := by
    refine sum_le_sum fun x _ => ?_
    split <;> linarith [h₀ x]
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole] at h₁
  refine h₁.trans (add_le_add le_rfl (le_trans ?_ (bill hc hn hb)))
  unfold overlap
  rw [sum_comm]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hp,he,hw⟩ := hb.1 y hy
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h D A hs ht U hu y hp he) hw

def Claim : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ J K : ℝ, 0 < J ∧ 0 < K ∧
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ (U Y : Finset ℕ) (w : ℕ → ℝ), (U = D ∨ U = A) ∧
        N ∈ Y ∧ 1 ≤ w N ∧ budget J N Y w ∧ ((unpaid N A U Y w).card:ℝ) ≤ K * scale N

theorem exact_cover : Published ↔ Claim := by
  constructor
  · intro h C hc
    obtain ⟨M,H,hM,_,hm⟩ := h C hc
    refine ⟨40,M,by norm_num,hM,?_⟩
    filter_upwards [FreeThreshold.totient_uniform,eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)] with N hu hn hh
    intro he D A hs ht
    have hp := hm N D A he hh hs.1 hs.2.1 hs.2.2.1
      ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
    refine ⟨D,{N},fun _ => 1,Or.inl rfl,mem_singleton_self _,le_rfl,?_,?_⟩
    · constructor
      · intro y hy
        rw [mem_singleton.mp hy]
        exact ⟨hn,he,zero_le_one⟩
      rw [sum_singleton,one_mul]
      have h₁ := ClassParameters.totient hn
      have hp' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
      have hφ : 0 < (N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
      rw [← one_div,div_eq_div_iff hp'.ne' hφ.ne',one_mul] at h₁
      apply le_of_mul_le_mul_right _ hφ
      rw [h₁]
      exact hu N hn le_rfl
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ D))).trans
      (hp.trans_eq (by unfold scale; ring))
  · intro h
    rw [PairedAsymptotic.exact_unpaired ExplicitCertificates.supply]
    intro C hc
    obtain ⟨J,K,hJ,hK,hu⟩ := h C hc
    have hp := coeff_pos hc
    refine ⟨K + (coeff C + 21)*J,by positivity,?_⟩
    filter_upwards [hu,fractional hc] with N hv hf
    intro he D A hs ht
    obtain ⟨U,Y,w,ho,_,_,hb,hm⟩ := hv he D A hs ht
    have hi : U ⊆ D ∨ U ⊆ A := ho.imp (fun h => h.subset) (fun h => h.subset)
    have hh : D.card = U.card := ho.elim (fun h => by rw [h]) (fun h => by rw [h,hs.2.2.1])
    rw [add_mul]
    have hl := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (s:=D \ paired N D) (t:=D) sdiff_subset)
    rw [hh] at hl
    exact hl.trans ((hf D A hs ht U hi J Y w hb).trans (add_le_add hm le_rfl))

end
end RareCover
