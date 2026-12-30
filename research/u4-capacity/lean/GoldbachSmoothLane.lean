import GoldbachSmoothBudget

/-!
# Sharp capacity for a single progression at every positive exponent
-/

namespace SmoothLane
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests
  RestrictedStock FineScale PairedBound CharacterTransfer ResidueSwap SmoothStock
  SwapAveraging SemiprimeReduction ShortStock LocalWeight TwistBoost SingleProgression
  SmoothTransfer SmoothWindow LaneBound MaskCapacity FixedCapacity PairedAsymptotic
open scoped Classical
noncomputable section

theorem alternative (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ target N ε →
      ∀ m : ℕ, legal N m →
        Far N k (multiple N m) ∨ large N m ε := by
  obtain ⟨K,hK,h⟩ := SmoothWindow.every k
  filter_upwards [h,SmoothStock.supply,conditions,SmoothTransfer.rules hε,SmoothTransfer.background hε K,legal_size,
    grow.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with N ha hs hc hcost hb hn hl hn'
  intro hr m hm
  refine or_iff_not_imp_left.mpr fun hz => ?_
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm.1
  have : NeZero m := ⟨by omega⟩
  have hu := below hm' (hm.2.2.trans hn.2.1)
  obtain ⟨A,D,hh,hA,hD,hsmall⟩ := hs (multiple N m) K hK (ha _ hu (closed N m) hz)
  have hw := SingleProgression.weight (by linarith : 0 < L N) hn.2.2 hm hh hb.2.1 hb.2.2.1 hb.2.2.2.2.2
  obtain ⟨v,hv,hb'⟩ := RestrictedStock.base hh
  have hclose : close (root N) (target N ε) A D (hit N m) (fun i => hit N m i*v) := by
    intro q _ χ hq
    have hmq : multiple N m (m*q) := ⟨q,NeZero.pos q,hq,dvd_refl _⟩
    have hg := LocalWeight.single hm.2.1 χ hmq hb'
    simp only [mul_one] at hg
    exact hg.trans hb.2.1
  have hw' : ∀ n : ℕ, hit N m n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    unfold hit
    split <;> simp
  obtain ⟨S,T,hS,hT,hd,hsize⟩ :=
    flexible (g:=fun n => m ∣ N-n) (by exact_mod_cast hn') hl hc.1 hc.2 hsmall hh hA hD hw' hv
      (fun _ => supported hm.1 hm.2.2 hn.1) hclose hr hw.2 hcost.1 hcost.2.1
  refine ⟨S,T,hS,hT,hd,?_⟩
  linarith only [hw.1,mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (α:=ℝ) m.totient)]


theorem missing (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ¬ represented N → ∀ m, legal N m →
      Far N k (multiple N m) ∨
        ∃ D A, Shape N D A ∧ Tests ε N D A ∧ lane N m D A ∧
          volume N ≤ 32768*(m.totient:ℝ)*D.card := by
  filter_upwards [SmoothLane.alternative k hε,grow.eventually (eventually_gt_atTop 0)]
    with N h hl
  intro hn m hm
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hn)
  have he : ((representations N).card:ℝ) ≤ target N ε := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold target root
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

theorem sharp (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N → ∀ m, legal N m →
      Far N k (multiple N m) ∨
        ∃ D A, Shape N D A ∧ Tests ε N D A ∧ lane N m D A ∧
          volume N ≤ 32768*(m.totient:ℝ)*D.card ∧
          (m.totient:ℝ)*D.card ≤ factor ε*volume N := by
  filter_upwards [SmoothLane.missing k hε,price (by positivity : (0:ℝ) ≤ ε)] with N h hp
  intro he hn m hm
  rcases h hn m hm with hz|⟨D,A,hs,ht,hh,hb⟩
  · exact Or.inl hz
  exact Or.inr ⟨D,A,hs,ht,hh,hb,hp he D A hs ht m (le_trans (by decide : 1 ≤ 2) hm.1)
    hm.2.2 (Or.inr fun n h => (hh.2 n h).2)⟩

theorem necessary (k : ℕ) {ε : ℝ} (hε : 0 < ε) {P}
    (h : Capacity ε (family P)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      ∀ m, legal N m → P N m → ¬ Far N k (multiple N m) →
        L N ≤ K*(m.totient:ℝ)*ell N := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨32768*B,by positivity,?_⟩
  filter_upwards [SmoothLane.missing k hε,hb,grow.eventually (eventually_gt_atTop 0),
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
    Capacity ε (family P) ↔ balanced P := by
  refine ⟨fun hc => ?_,LaneBound.sufficient (by positivity)⟩
  obtain ⟨K,hK,hb⟩ := SmoothLane.necessary 1 hε hc
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with N hn
  exact fun he hr m hm hp => hn he hr m hm hp (SmoothWindow.excludes h _ _ _)

end
end SmoothLane
