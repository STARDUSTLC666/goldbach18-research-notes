import GoldbachLane

/-!
# When one congruence is enough

The modulus may vary with N. The universal zero hypothesis is only
used to remove the localized alternative in the necessary direction.
-/

namespace LaneBound
open Finset Filter Real TwistLevels PairedAsymptotic MaskCapacity ClassCapacity
  CharacterTransfer SwapAveraging SemiprimeReduction FixedCapacity LocalStrip
  FineScale LocalWeight SingleProgression PairedBound
open scoped Classical
noncomputable section

theorem missing {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ¬ represented N → ∀ m, legal N m →
      Cross N 0 (multiple N m) ∨
        ∃ D A, Shape N D A ∧ Tests (2+ε) N D A ∧ lane N m D A ∧
          volume N ≤ 32768*(m.totient:ℝ)*D.card := by
  filter_upwards [SingleProgression.alternative 0 hε,grow.eventually (eventually_gt_atTop 0)]
    with N h hl
  intro hn m hm
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hn)
  have he : ((representations N).card:ℝ) ≤ allowance N 0 ε := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold allowance err root
    positivity
  rcases h he m hm with hz|⟨D,A,hs,ht,hD,hb⟩
  · exact Or.inl hz
  right
  refine ⟨D,A,hs,by simpa [index] using ht,⟨?_,?_⟩,hb⟩
  · intro n hd
    have hv := (hD.2.1 n hd).resolve_left (by simp [hem])
    exact ⟨hv.1,hv.2.2⟩
  intro n ha
  have hv := hD.2.2 n ha
  exact ⟨hv.1,hv.2.2⟩

theorem sharp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N → ∀ m, legal N m →
      Cross N 0 (multiple N m) ∨
        ∃ D A, Shape N D A ∧ Tests (2+ε) N D A ∧ lane N m D A ∧
          volume N ≤ 32768*(m.totient:ℝ)*D.card ∧
          (m.totient:ℝ)*D.card ≤ factor (2+ε)*volume N := by
  filter_upwards [missing hε,price (by positivity : (0:ℝ) ≤ 2+ε)] with N h hp
  intro he hn m hm
  rcases h hn m hm with hz|⟨D,A,hs,ht,hh,hb⟩
  · exact Or.inl hz
  exact Or.inr ⟨D,A,hs,ht,hh,hb,hp he D A hs ht m (le_trans (by decide : 1 ≤ 2) hm.1)
    hm.2.2 (Or.inr fun n h => (hh.2 n h).2)⟩

theorem necessary {ε : ℝ} (hε : 0 < ε) {P}
    (h : Capacity (2+ε) (family P)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      ∀ m, legal N m → P N m → ¬ Cross N 0 (multiple N m) →
        L N ≤ K*(m.totient:ℝ)*ell N := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨32768*B,by positivity,?_⟩
  filter_upwards [missing hε,hb,grow.eventually (eventually_gt_atTop 0),
    grow₂.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with N hh hu hl he hn
  intro hev hneg m hm hp hz
  obtain ⟨D,A,hs,ht,hf,hb⟩ := (hh hneg m hm).resolve_left hz
  have hd := hu hev D A hs ht ⟨m,hm,hp,hf⟩
  rw [← base_scale] at hd
  have hg : 0 < base N := by change 0 < (N:ℝ)*ell N/L N^3; positivity
  apply le_of_mul_le_mul_right _ hg
  unfold volume at hb
  change (D.card:ℝ) ≤ B*(ell N*base N) at hd
  linarith only [hb,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) m.totient)]

theorem threshold {ε : ℝ} (hε : 0 < ε) (h : PsiWindow.PrimitiveLine) (P) :
    Capacity (2+ε) (family P) ↔ balanced P := by
  refine ⟨fun hc => ?_,sufficient (by positivity)⟩
  obtain ⟨K,hK,hb⟩ := necessary hε hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with N hn
  exact fun he hr m hm hp => hn he hr m hm hp (LocalStrip.excludes h _ _ _)

def single (m : ℕ) := fun (_ q : ℕ) => q = m

theorem fixed {ε : ℝ} (hε : 0 < ε) (h : PsiWindow.PrimitiveLine) {m : ℕ} (hm : 2 ≤ m) :
    Capacity (2+ε) (family (single m)) ↔
      ∀ᶠ N : ℕ in atTop, Even N → N.Coprime m → represented N := by
  rw [threshold hε h]
  constructor
  · rintro ⟨K,hK,hb⟩
    filter_upwards [hb,logpower 1 (K*m.totient+1),grow₂.eventually (eventually_gt_atTop 0),
      grow.eventually (eventually_ge_atTop (m:ℝ))] with N hn ht he hl
    intro hev hc
    have h2 : (1:ℝ) ≤ m := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hm)
    have hg : (m:ℝ) ≤ L N ^ 2 := hl.trans (le_self_pow₀ (h2.trans hl) (by decide))
    by_contra hz
    have h' := hn hev hz m ⟨hm,hc,hg⟩ rfl
    rw [pow_one] at ht
    linarith
  intro hb
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hb] with N hh
  intro he hn q hq hq'
  change q = m at hq'
  subst q
  exact (hn (hh he hq.2.1)).elim

end
end LaneBound
