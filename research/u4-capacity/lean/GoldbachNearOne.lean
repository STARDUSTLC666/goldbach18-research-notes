import GoldbachDilution

/-!
# The fixed modulus case down to every test exponent greater than one
-/

namespace Dilution
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests LocalStrip
  RestrictedStock NarrowLayers FineScale PairedBound CharacterTransfer ResidueSwap
  SwapAveraging SemiprimeReduction ShortStock LocalWeight SingleProgression MaskCapacity
  LaneBound FixedCapacity PairedAsymptotic
open scoped Classical
noncomputable section

theorem alternative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ target N ε →
      ∀ m : ℕ, legal N m →
        Cross N 0 (multiple N m) ∨
        ∃ S T, Shape N S T ∧ Tests (1+ε) N S T ∧ placed N (fun n => m ∣ N-n) S T ∧
          gain N ε * base N ≤ 32768 * (m.totient:ℝ) * S.card := by
  obtain ⟨K,hK,h⟩ := analytic
  have heps := (room hε).1
  filter_upwards [h,supply,calibration hε,background 0 heps K,negligible 0 heps,legal_size,
    grow.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with N ha hs hcost hb hne hn hl hn'
  intro hr m hm
  refine or_iff_not_imp_left.mpr fun hz => ?_
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm.1
  have : NeZero m := ⟨by omega⟩
  have hu := below hm' (hm.2.2.trans hn.2.1)
  obtain ⟨A,D,hh,hA,hD⟩ := hs 0 (multiple N m) K hK hu (ha 0 _ hu (closed N m) hz)
  have hw := weight (by linarith : 0 < L N) hn.2.2 hm hh hb.2.1 hb.2.2.1 hne
  obtain ⟨v,hv,hb'⟩ := RestrictedStock.base hh
  have hclose : close (root N) (allowance N 0 (slack ε)) A D (hit N m) (fun i => hit N m i*v) := by
    intro q _ χ hq
    have hmq : multiple N m (m*q) := ⟨q,NeZero.pos q,hq,dvd_refl _⟩
    have hg := LocalWeight.single hm.2.1 χ hmq hb'
    simp only [mul_one] at hg
    exact hg.trans hb.2.1
  have hw' : ∀ n : ℕ, hit N m n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    unfold hit
    split <;> simp
  let u := fun i => ratio N ε * hit N m i
  have hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    exact ⟨mul_nonneg hcost.1.1 (hw' n).1,
      (mul_le_of_le_one_right hcost.1.1 (hw' n).2).trans hcost.1.2⟩
  have hm' : mass A u = ratio N ε * mass A (hit N m) := by unfold mass u; rw [mul_sum]
  have hmass : 6*target N ε ≤ mass A u := by
    rw [hm',target]
    linarith only [mul_le_mul_of_nonneg_left hw.2 hcost.1.1]
  obtain ⟨S,T,hS,hT,hd,hsize⟩ :=
    flexible (g:=fun n => m ∣ N-n) (by exact_mod_cast hn') hl hh hA hD hu hv
      (fun _ h h' => supported hm.1 hm.2.2 hn.1 h (right_ne_zero_of_mul h'))
      (scale_close hcost.1.1 hclose) hr hmass hcost.2.1 hcost.2.2
  refine ⟨S,T,hS,hT,hd,?_⟩
  have he : ratio N ε * volume N = gain N ε * base N := by
    have hp : 0 < L N := by linarith
    unfold ratio volume
    field_simp
  rw [← he]
  rw [hm'] at hsize
  linarith only [mul_le_mul_of_nonneg_left hw.1 hcost.1.1,
    mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (α:=ℝ) m.totient)]

theorem fixed_zero {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 2 ≤ m)
    (hc : Capacity (1+ε) (family (LaneBound.single m))) :
    ∀ᶠ N : ℕ in atTop, Even N → N.Coprime m → ¬ represented N →
      Cross N 0 (multiple N m) := by
  obtain ⟨B,hB,hb⟩ := hc
  have hs := (room (room hε).1).1
  filter_upwards [hb,alternative hε,slow hs (32768*B*m.totient+1),
    grow.eventually (eventually_ge_atTop (m:ℝ)),grow₂.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N h hu hg hl he hn
  intro hev hp hr
  have h2 : (1:ℝ) ≤ m := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hm)
  have hx := h2.trans hl
  have hm' : legal N m := ⟨hm,hp,hl.trans (le_self_pow₀ hx (by decide))⟩
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hr)
  have ht : ((representations N).card:ℝ) ≤ target N ε := by
    rw [hem,card_empty,Nat.cast_zero]
    have hl' : 0 < L N := by linarith
    unfold target ratio allowance gain err root
    positivity
  refine (hu ht m hm').resolve_right ?_
  rintro ⟨D,A,hD,hT,hd,hmass⟩
  have hbox : lane N m D A := by
    constructor
    · intro p hh
      obtain ⟨h₁,_,h₂⟩ := (hd.2.1 p hh).resolve_left (by simp [hem])
      exact ⟨h₁,h₂⟩
    intro n hh
    exact ⟨(hd.2.2 n hh).1,(hd.2.2 n hh).2.2⟩
  have hle := h hev D A hD hT ⟨m,hm',rfl,hbox⟩
  have hb' : 0 < base N := by
    have hl' : 0 < L N := by linarith
    change 0 < (N:ℝ)*ell N/L N^3
    positivity
  rw [← base_scale] at hle
  change (D.card:ℝ) ≤ B*(ell N*base N) at hle
  change (32768*B*m.totient+1) * ell N ≤ gain N ε at hg
  linarith only [hmass,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) m.totient),
    mul_le_mul_of_nonneg_right hg hb'.le,mul_pos he hb']

theorem fixed {ε : ℝ} (hε : 0 < ε) (h : PsiWindow.PrimitiveLine) {m : ℕ} (hm : 2 ≤ m) :
    Capacity (1+ε) (family (LaneBound.single m)) ↔
      ∀ᶠ N : ℕ in atTop, Even N → N.Coprime m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  constructor
  · intro hc
    filter_upwards [fixed_zero hε hm hc] with N hn
    exact fun he hp => by_contradiction fun hr => LocalStrip.excludes h _ _ _ (hn he hp hr)
  intro h'
  apply LaneBound.sufficient (by positivity)
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h'] with N hh
  intro he hn q hq hs
  change q = m at hs
  subst q
  exact (hn (hh he hq.2.1)).elim

end
end Dilution
