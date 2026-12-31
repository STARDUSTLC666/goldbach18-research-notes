import GoldbachCommonErrors

/-!
# Simultaneous bounds for every eligible class and every list of omitted primes
-/

namespace CommonRows
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors MaskCapacity EulerBounds ClassCapacity
open scoped Classical
noncomputable section

def constant (C : ℝ) := 2 * coeff (extra C) + 5

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < constant C := by
  have h := coeff_pos (C:=extra C) (by unfold extra; positivity)
  unfold constant
  positivity

theorem payment {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 →
    (level N:ℝ)^4 * (tolerance C N + 1) ≤ rate N / m := by
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.logpower 1 (8*(C+4)),
    eventually_gt_atTop 1] with N h he hn
  intro m hm hQ
  change 8*(C+4) * log (log N)^1 ≤ log N at he
  rw [pow_one] at he
  have h₀ : (1:ℝ) < N := by exact_mod_cast hn
  have h₁ := zero_lt_one.trans_le h.2.1
  have h₂ : (1:ℝ) ≤ level N := by exact_mod_cast (positives h.2.2.1).1
  have h₃ : (level N:ℝ)^6 ≤ SemiprimeReduction.lower C N := by
    have hy : 0 < SemiprimeReduction.lower C N := by unfold SemiprimeReduction.lower smoothScale; positivity
    have hx : log (level N) ≤ log N / 16 :=
      (log_le_log (zero_lt_one.trans_le h₂) (Nat.floor_le
        (Real.exp_pos (log N / 16)).le)).trans_eq (Real.log_exp _)
    rw [← log_le_log_iff (by positivity) hy,Real.log_pow,CapacityUpper.log_lower h₀]
    norm_num
    linarith only [he,hx]
  have htol : 0 ≤ tolerance C N + 1 := by unfold tolerance; positivity
  have h₄ : 2 ≤ log N := by linarith only [h.2.2.1,h.2.2.2.1]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (level N:ℝ)^4 * (tolerance C N + 1) * (level N:ℝ)^2 := by
      gcongr
      exact_mod_cast hQ
    _ = (level N:ℝ)^6 * (tolerance C N + 1) := by ring
    _ ≤ 2*N / (log N)^4 := (mul_le_mul_of_nonneg_right h₃ htol).trans (price hc h.2.1 h₀.le).2
    _ ≤ rate N := by
      unfold rate
      field_simp
      linarith

theorem comparison {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 → tau m ≤ (log N)^22 →
    ∀ b < N, b ∉ bad C N A → ∀ J : Finset ℕ, tiny N J →
    ((row N m b J (D ∪ A)).card:ℝ) ≤
      2 * ((row N m b J (balanced (extra C) N A)).card:ℝ) + 5 * (rate N / m) := by
  filter_upwards [LocalTransfer.transfer (C:=C),payment hc] with N h hp
  intro D A hs ht m hm hQ hτ b hb hgood J hJ
  have h₁ := h D A hs ht m hm hQ b J hJ
  have h₂ := safe hb (fun h => hgood (mem_union_left _ h) :
    b ∉ high N (LocalSieve.tail N)) hm hQ hτ
  have h₃ := safe hb (fun h => hgood (mem_union_right _ h) :
    b ∉ high N (flag (abandoned C N A))) hm hQ hτ
  rw [CommonErrors.count m b N (abandoned C N A) (fun _ h => (hs.2.1 _ (Finset.mem_sdiff.mp h).1).2.1)] at h₃
  have h₄ : ((row N m b J A).card:ℝ) ≤ ((row N m b J (balanced (extra C) N A)).card:ℝ)
      + ((LocalTransfer.slice m b (abandoned C N A)).card:ℝ) := by
    have u : row N m b J A ⊆ row N m b J (balanced (extra C) N A) ∪
        LocalTransfer.slice m b (abandoned C N A) := by
      unfold row LocalTransfer.slice abandoned
      grind
    exact_mod_cast (card_le_card u).trans (card_union_le _ _)
  have h₅ : ((row N m b J (D ∪ A)).card:ℝ) ≤
      ((row N m b J D).card:ℝ) + ((row N m b J A).card:ℝ) := by
    have u : row N m b J (D ∪ A) ⊆ row N m b J D ∪ row N m b J A := by
      unfold row LocalTransfer.slice
      grind
    exact_mod_cast (card_le_card u).trans (card_union_le _ _)
  linarith only [h₁,h₂,h₃,h₄,h₅,hp m hm hQ]

theorem progression {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 → tau m ≤ (log N)^22 →
    ∀ b < N, b ∉ bad C N A → ∀ J : Finset ℕ, tiny N J → (∀ p ∈ J, ¬p ∣ N) →
    (∀ p ∈ J, ¬p ∣ m) → (m.totient:ℝ) * (row N m b J (D ∪ A)).card ≤
        constant C * base N * E (OffsetSieve.allowed N J) := by
  have he' : 0 ≤ extra C := by unfold extra; positivity
  filter_upwards [comparison hc,OffsetSieve.progression he',ProfileSquares.asymptotics]
    with N h hu hn
  intro he D A hs ht m hm hQ hτ b hb hgood J hJ hnJ hmJ
  let V := row N m b J (balanced (extra C) N A)
  let U := b+N*m
  have hv : V ⊆ balanced (extra C) N A := (filter_subset _ _).trans (filter_subset _ _)
  have ha : ∀ a ∈ A, a < N := fun _ ha => (hs.2.1 _ ha).2.1
  have hU : N ≤ U := (Nat.le_mul_of_pos_right N hm).trans (Nat.le_add_left _ _)
  have h₀ : ∀ a ∈ V, m ∣ U-a ∧ ∀ p ∈ J, ¬p ∣ N-a := by
    intro a ha'
    obtain ⟨hh,hr⟩ := mem_filter.mp ha'
    have haU := (ha a (mem_core.mp (hv ha')).1).le.trans hU
    have hbU : b ≡ U [MOD m] := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _)
    exact ⟨(Nat.modEq_iff_dvd' haU).mp ((mem_filter.mp hh).2.trans hbU),hr⟩
  have h₁ := hu he U hU m hm hQ J hnJ hmJ A ha V hv h₀
  have h₂ := mul_le_mul_of_nonneg_left (h D A hs ht m hm hQ hτ b hb hgood J hJ)
    (Nat.cast_nonneg (α:=ℝ) m.totient)
  have h₃ : (m.totient:ℝ) * (rate N / m) ≤ base N * E (OffsetSieve.allowed N J) := by
    have hr : 0 ≤ rate N := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (log_natCast_nonneg _) _)
    have hh : rate N ≤ base N := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hn.2.2.1) (pow_nonneg (log_natCast_nonneg _) _)
    have hge : 1 ≤ E (OffsetSieve.allowed N J) :=
      E_ge fun _ h' => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h').1).2
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le m))
      (div_nonneg hr (Nat.cast_nonneg _))).trans ?_
    rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    exact hh.trans (le_mul_of_one_le_right (hr.trans hh) hge)
  unfold constant
  unfold V at h₁
  linarith only [h₁,h₂,h₃]

end
end CommonRows
