import GoldbachLongProfile

/-!
# An absolute discrepancy bound for any collection of labels and a profile matching
-/

namespace LongMatching
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProfileVariation ProfileMatching ProfileTypical

theorem variation {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → LongProfile.allowed N q → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A → ∀ T : Finset (ℕ × ℕ),
      (∑ v ∈ T, |countAt N q D v - countAt N q (balanced C N A) v|) ≤ 268 * unitError N := by
  filter_upwards [LongProfile.transfer hC,payment hC] with N h hp
  intro q hq hl D A hs ht T
  let z (v : ℕ × ℕ) := countAt N q D v - countAt N q (balanced C N A) v
  let w (v : ℕ × ℕ) : ℝ := if 0 ≤ z v then 1 else -1
  let f (u : ℕ × ℕ) := ∑ v ∈ T, if u = v then w v else 0
  have hf (u : ℕ × ℕ) : |f u| ≤ 1 := by
    rw [show f u = _ from sum_ite_eq T u w]
    unfold w
    split_ifs <;> simp
  have hu := h q hq hl D A hs ht f hf
  have hv := (truncate hf C N q A).trans (hp.2 D A hs ht)
  have hh : (∑ d ∈ D, f (label N q d)) - (∑ a ∈ balanced C N A, f (label N q a)) ≤
      268 * unitError N := by linarith only [hu,hv]
  unfold f at hh
  rw [weighted,weighted,← sum_sub_distrib] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro v _
  rw [← sub_mul]
  change |z v| = z v * w v
  unfold w
  split
  · rename_i hpos
    rw [abs_of_nonneg hpos,mul_one]
  · rename_i hneg
    rw [abs_of_neg (lt_of_not_ge hneg),mul_neg_one]

theorem events {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → LongProfile.allowed N q → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A → ∀ T : Finset (ℕ × ℕ),
      ((cell N q T D).card:ℝ) ≤ (cell N q T (balanced C N A)).card + 268 * unitError N := by
  filter_upwards [variation hC] with N h
  intro q hq hl D A hs ht T
  have hb := (sum_le_sum (s:=T) (fun v _ =>
    le_abs_self (countAt N q D v - countAt N q (balanced C N A) v))).trans
    (h q hq hl D A hs ht T)
  rw [sum_sub_distrib,count_sum,count_sum] at hb
  linarith only [hb]

theorem matching {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → LongProfile.allowed N q → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A →
      ∃ f : ℕ → ℕ, Set.BijOn f (D : Set ℕ) (A : Set ℕ) ∧
        ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ 268 * unitError N ∧
        ∀ d ∈ V, f d ∈ balanced C N A ∧ label N q d = label N q (f d) := by
  filter_upwards [events hC] with N he
  intro q hq hl D A hs ht
  have hsub (a : ℕ) (ha : a ∈ balanced C N A) : a ∈ A :=
    (SemiprimeReduction.mem_core.mp ha).1
  have hn : 0 ≤ 268 * unitError N := by
    unfold unitError
    have := Real.log_natCast_nonneg N
    positivity
  obtain ⟨V,hv,hb,g,hg,hm⟩ := hall (fun a h => (hs.2.1 a (hsub a h)).2.1) hn (he q hq hl D A hs ht)
  obtain ⟨f,hf,hfg⟩ := complete hs.2.2.1 hv hg (fun d h => hsub _ (hm d h).1)
  refine ⟨f,hf,V,hv,hb,fun d h => ?_⟩
  rw [hfg d h]
  exact hm d h

theorem sparse_bound {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → LongProfile.allowed N q → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A →
    ((sparse C N q D A).card:ℝ) ≤ 270 * Real.log N * unitError N := by
  filter_upwards [variation hC,ProfileSquares.asymptotics] with N hv hn
  intro q hq hq' D A hs ht
  have hl := hn.2.1
  let T := (labelSet N q).filter fun v => ¬plenty C N q D A v
  have hp (v : ℕ × ℕ) : 0 ≤ threshold N q v := by unfold threshold unitError; positivity
  have h₁ := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun v => ¬plenty C N q D A v)
    (labelSet N q)) (fun v _ _ => hp v)).trans (total_threshold hl hq)
  have h₂ := mul_le_mul_of_nonneg_left (hv q hq hq' D A hs ht T) (zero_le_one.trans hl)
  have hc (v : ℕ × ℕ) (hv : v ∈ T) :
      countAt N q D v ≤ threshold N q v + Real.log N *
        |countAt N q D v - countAt N q (balanced C N A) v| :=
    charge hl (hp v) (mem_filter.mp hv).2
  have hu := sum_le_sum hc
  rw [count_sum,sum_add_distrib,← mul_sum] at hu
  change ((cell N q T D).card:ℝ) ≤ _
  change (∑ v ∈ T, threshold N q v) ≤ _ at h₁
  linarith only [hu,h₁,h₂]

theorem plentiful {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → LongProfile.allowed N q → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A →
    ∃ f : ℕ → ℕ, Set.BijOn f (D : Set ℕ) (A : Set ℕ) ∧
      ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ 670 * Real.log N * unitError N ∧
        ∀ d ∈ V, f d ∈ balanced C N A ∧ label N q d = label N q (f d) ∧
          part N (N-d) ≤ level N ∧ plenty C N q D A (label N q d) := by
  filter_upwards [matching hC,sparse_bound hC,long_bound,ProfileSquares.asymptotics]
    with N hm hb hu hn
  intro q hq hq' D A hs ht
  obtain ⟨f,hf,U,hU,hh,he⟩ := hm q hq hq' D A hs ht
  let S := sparse C N q D A
  let W := long N D
  let V := U \ (S ∪ W)
  have hv : V ⊆ D := Finset.sdiff_subset.trans hU
  refine ⟨f,hf,V,hv,?_,?_⟩
  · have hsub : D \ V ⊆ (D \ U) ∪ (S ∪ W) := by
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := Finset.mem_sdiff.mp hd
      by_cases h : d ∈ S ∪ W
      · exact mem_union_right _ h
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd₁,fun hm => hd₂ (Finset.mem_sdiff.mpr ⟨hm,h⟩)⟩)
    have hc : ((D \ V).card:ℝ) ≤ (D \ U).card + ((S.card:ℝ) + W.card) := by
      exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le S W) _))
    have hl := hn.2.1
    have hx := le_mul_of_one_le_left (show 0 ≤ unitError N by unfold unitError; positivity) hl
    have hb' : (S.card:ℝ) ≤ _ := hb q hq hq' D A hs ht
    have hu' : (W.card:ℝ) ≤ _ := hu D (fun _ h => (hs.1 _ h).2)
    linarith only [hc,hb',hu',hx,hh]
  · intro d hd
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_sdiff.mp hd
    have hd' := hU hd₁
    refine ⟨(he d hd₁).1,(he d hd₁).2,le_of_not_gt ?_,?_⟩
    · exact fun h => hd₂ (mem_union_right _ (mem_filter.mpr ⟨hd',h⟩))
    · by_contra h
      exact hd₂ (mem_union_left _ (mem_filter.mpr
        ⟨hd',mem_filter.mpr ⟨in_labelSet hq (hs.1 d hd').2,h⟩⟩))

end
end LongMatching
