import GoldbachExactRoot

/-!
# The fixed modulus equivalence at exponent zero
-/

namespace ExactRoot
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests
  RestrictedStock FineScale PairedBound CharacterTransfer ResidueSwap SmoothStock
  SwapAveraging SemiprimeReduction ShortStock LocalWeight TwistBoost SingleProgression
  SmoothTransfer SmoothWindow LaneBound MaskCapacity FixedCapacity PairedAsymptotic
open scoped Classical
noncomputable section

theorem missing (k : ℕ) :
    ∃ J : ℝ, 0 < J ∧
    ∀ᶠ N : ℕ in atTop, ¬ represented N → ∀ m, legal N m →
      Far N k (multiple N m) ∨
        ∃ D A, Shape N D A ∧ Tests 0 N D A ∧ lane N m D A ∧
          volume N ≤ J*ell N*(m.totient:ℝ)*D.card := by
  obtain ⟨J,hJ,hh⟩ := ExactRoot.alternative k
  refine ⟨J,hJ,?_⟩
  filter_upwards [hh] with N h
  intro hn m hm
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hn)
  have he : ((representations N).card:ℝ) ≤ root N/100 := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold root
    positivity
  rcases h he m hm with hz|⟨D,A,hs,ht,hD,hb⟩
  · exact Or.inl hz
  right
  refine ⟨D,A,hs,ht,⟨?_,?_⟩,hb⟩
  · intro n hd
    have hv := (hD.2.1 n hd).resolve_left (by simp [hem])
    exact ⟨hv.1,hv.2.2⟩
  intro n ha
  have hv := hD.2.2 n ha
  exact ⟨hv.1,hv.2.2⟩

theorem necessary (k : ℕ) {P}
    (h : Capacity 0 (family P)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      ∀ m, legal N m → P N m → ¬ Far N k (multiple N m) →
        L N ≤ K*(m.totient:ℝ)*ell N^2 := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨J,hJ,hh⟩ := ExactRoot.missing k
  refine ⟨J*B,by positivity,?_⟩
  filter_upwards [hh,hb,grow.eventually (eventually_gt_atTop 0),
    grow₂.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with N hmis hu hl he hn
  intro hev hneg m hm hp hz
  obtain ⟨D,A,hs,ht,hf,hb⟩ := (hmis hneg m hm).resolve_left hz
  have hd := hu hev D A hs ht ⟨m,hm,hp,hf⟩
  rw [← base_scale] at hd
  have hg : 0 < base N := by change 0 < (N:ℝ)*ell N/L N^3; positivity
  apply le_of_mul_le_mul_right _ hg
  unfold volume at hb
  change (D.card:ℝ) ≤ B*(ell N*base N) at hd
  linarith only [hb,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ J*ell N*m.totient)]

theorem fixed (h : PsiWindow.PrimitiveLine) {m : ℕ} (hm : 2 ≤ m) :
    Capacity 0 (family (LaneBound.single m)) ↔
      ∀ᶠ N : ℕ in atTop, Even N → N.Coprime m → represented N := by
  constructor
  · intro hc
    obtain ⟨K,hK,hb⟩ := ExactRoot.necessary 1 hc
    filter_upwards [hb,logpower 2 (K*m.totient+1),grow₂.eventually (eventually_gt_atTop 0),
      grow.eventually (eventually_ge_atTop (m:ℝ))] with N hn ht he hl
    intro hev hc
    have h2 : (1:ℝ) ≤ m := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hm)
    have hg : (m:ℝ) ≤ L N ^ 2 := hl.trans (le_self_pow₀ (h2.trans hl) (by decide))
    by_contra hz
    have h' := hn hev hz m ⟨hm,hc,hg⟩ rfl (SmoothWindow.excludes h _ _ _)
    linarith [sq_pos_of_pos he]
  intro hb
  apply LaneBound.sufficient le_rfl
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hb] with N hh
  intro he hn q hq hq'
  change q = m at hq'
  subst q
  exact (hn (hh he hq.2.1)).elim

end
end ExactRoot
