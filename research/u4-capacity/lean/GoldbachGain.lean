import GoldbachBisect

/-!
# Extra shared entries increase the covered proportion
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
open scoped Classical
noncomputable section

theorem gain {N : ℕ} {S T : Finset ℕ} (hc : TagCover.covers N T S)
    (ht : T.Nonempty) (P : Finset ℕ) :
    ∃ p ∈ T, (S.card:ℝ) - cardinal N P S ≤
      T.card * (cardinal N (insert p P) S - cardinal N P S) := by
  let U := TagCover.tagged N P S
  let V := fun p : ℕ => TagCover.tagged N (insert p P) S
  let W := fun p => V p \ U
  obtain ⟨p,hp,hm⟩ := exists_max_image T (fun r => (W r).card) ht
  have hu : U ⊆ S := filter_subset _ _
  have hv : U ⊆ V p := by
    intro n hn
    obtain ⟨h,r,hr,hd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h,r,mem_insert_of_mem hr,hd⟩
  have hw : S \ U ⊆ T.biUnion W := by
    intro n hn
    obtain ⟨hs,hn'⟩ := mem_sdiff.mp hn
    obtain ⟨r,hr,hg⟩ := hc n hs
    exact mem_biUnion.mpr ⟨r,hr,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hs,r,mem_insert_self _ _,hg⟩,hn'⟩⟩
  have hh : (S \ U).card ≤ T.card * (W p).card := by
    refine (card_le_card hw).trans (card_biUnion_le.trans ((sum_le_sum hm).trans_eq ?_))
    simp
  have h₁ : (((S \ U).card:ℕ):ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hu
  have h₂ : ((W p).card:ℝ) + U.card = (V p).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hv
  refine ⟨p,hp,?_⟩
  change (S.card:ℝ) - U.card ≤ T.card * (((V p).card:ℝ) - U.card)
  rw [← h₁,← h₂,add_sub_cancel_right,add_sub_cancel_right]
  exact_mod_cast hh

theorem improve {N : ℕ} {P S T : Finset ℕ}
    (hc : TagCover.covers N T S) (ht : T.Nonempty) (hp : P ⊆ T)
    (h : (S.card:ℝ)/2 ≤ cardinal N P S) (k : ℕ) :
    ∃ U ⊆ T, (U \ P).card ≤ k ∧
      ((3:ℝ)/4 * S.card ≤ cardinal N U S ∨
        (k:ℝ)*S.card ≤ 4*T.card*(cardinal N U S - (S.card:ℝ)/2)) := by
  induction k with
  | zero =>
    exact ⟨P,hp,by simp,Or.inr (by
      rw [Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h))⟩
  | succ k ih =>
    obtain ⟨U,hu,hk,hv⟩ := ih
    by_cases hg : (3:ℝ)/4 * S.card ≤ cardinal N U S
    · exact ⟨U,hu,hk.trans (Nat.le_succ _),Or.inl hg⟩
    obtain ⟨p,hp',hh⟩ := gain hc ht U
    have hsub : insert p U \ P ⊆ insert p (U \ P) := by
      intro n hn
      obtain ⟨hm,hn'⟩ := mem_sdiff.mp hn
      rcases mem_insert.mp hm with rfl|hr
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hr,hn'⟩)
    refine ⟨insert p U,insert_subset hp' hu,
      (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hk)),Or.inr ?_⟩
    rw [Nat.cast_succ]
    linarith only [hv.resolve_left hg,hh,not_le.mp hg]

theorem quota {N k : ℕ} {P S T : Finset ℕ} {δ : ℝ}
    (hc : TagCover.covers N T S) (ht : T.Nonempty) (hp : P ⊆ T)
    (h : (S.card:ℝ)/2 ≤ cardinal N P S) (hδ : δ ≤ 1/4) (hk : 4*(T.card:ℝ)*δ ≤ k) :
    ∃ U ⊆ T, (U \ P).card ≤ k ∧ (1/2+δ)*(S.card:ℝ) ≤ cardinal N U S := by
  obtain ⟨U,hu,h₁,h₂⟩ := improve hc ht hp h k
  refine ⟨U,hu,h₁,?_⟩
  rcases h₂ with hh|hh
  · linarith only [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) S.card),hh]
  have ht' : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  apply le_of_mul_le_mul_left _ ht'
  linarith only [hh,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) S.card)]

end
end PartialCover
