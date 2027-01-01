import GoldbachWaveComplex

/-!
# The loss on passing to units is small for every modulus up to N
-/

namespace WaveUnits
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open SignalLift ProfileTransfer MaskCapacity OrbitPhase OrbitSieve

def Side (D A U : Finset ℕ) := U ⊆ D ∨ U ⊆ A

theorem size {N : ℕ} {D A U : Finset ℕ} (hs : Shape N D A) (hu : Side D A U) :
    (U.card:ℝ) ≤ D.card := by
  rcases hu with hu|hu
  · exact Nat.cast_le.mpr (card_le_card hu)
  rw [hs.2.2.1]
  exact Nat.cast_le.mpr (card_le_card hu)

theorem added {C : ℝ} {N q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ N) {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A) :
    ((losses q A).card:ℝ) ≤ 2 * log N * (tolerance C N + 1) := by
  have hh : √N ≤ tolerance C N :=
    le_mul_of_one_le_right (sqrt_nonneg _) (Real.one_le_rpow hl hc)
  apply SignalLift.bound hq (by linarith [sqrt_nonneg N])
  intro p hp
  by_cases h : (p:ℝ) ≤ √N
  · exact prime_fiber hp h (fun d hd => (hs.1 d hd).1) hs.2.2.1 (pass ht)
  have hu : A.filter (fun a => p ∣ a) ⊆ (range (⌊√N⌋₊+1)).image (fun j => p*j) := by
    intro a ha
    obtain ⟨ha,⟨j,rfl⟩⟩ := mem_filter.mp ha
    refine mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),rfl⟩
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.pos : 0 < (p:ℝ))
    calc
      _ ≤ (N:ℝ) := by exact_mod_cast (hs.2.1 _ ha).2.1.le
      _ = √N * √N := (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sqrt_nonneg _)
  have hv := (card_le_card hu).trans card_image_le
  rw [card_range] at hv
  have hw := Nat.cast_le (α:=ℝ) |>.mpr hv
  push_cast at hw
  linarith only [hh,hw,Nat.floor_le (Real.sqrt_nonneg N)]


theorem loss {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, Side D A U → ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N →
      ((losses q U).card:ℝ) ≤ 4*base N := by
  filter_upwards [ProfileTransfer.payment hc,ClassParameters.levels,
    ProfileSquares.asymptotics,OrbitEuler.spare] with N h hl hn hg
  intro D A hs ht U hu q hz hq
  have hv : (q:ℝ) ≤ N := by exact_mod_cast hq
  have hw : 0 ≤ tolerance C N := by unfold tolerance;positivity
  have ha : ((losses q U).card:ℝ) ≤ 2*log N * (tolerance C N+1) := by
    rcases hu with hd|ha
    · exact (SignalLift.deleted hv (D:=U) (fun u he => (hs.1 _ (hd he)).1)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ha))).trans
      (added hv hc hn.2.1 hs ht)
  have hp := zero_lt_one.trans_le hn.2.1
  have he := (le_self_pow₀ hn.2.1 (by decide : 5 ≠ 0)).trans hl.2.2.1
  have hk := he.trans (le_self_pow₀ (hn.2.1.trans he) (by decide : 4 ≠ 0))
  have hi : unitError N ≤ base N :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ hn.2.1 (by decide : 4 ≤ 5))).trans hg
  linarith only [hi,h.1,ha,mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ tolerance C N + 1)]

theorem count (X Y : Finset ℕ) (q : ℕ) :
    |((X ∩ eligible Y q).card:ℝ) - (X ∩ Y).card| ≤ (losses q Y).card := by
  have hu : X ∩ eligible Y q ⊆ X ∩ Y := inter_subset_inter (Subset.refl _) (filter_subset _ _)
  have hs : X ∩ Y ⊆ (X ∩ eligible Y q) ∪ losses q Y := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    by_cases hh : x.Coprime q
    · exact mem_union_left _ (mem_inter.mpr ⟨h₁,mem_filter.mpr ⟨h₂,hh⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h₂,hh⟩)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hu))),
    sub_le_iff_le_add',← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))

end
end WaveUnits
