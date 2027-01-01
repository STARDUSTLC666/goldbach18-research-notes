import GoldbachWaveRank

/-!
# Rank deficit and uniform conditioning on a fixed disk at a large prime modulus
-/

namespace WaveTarget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveRank WaveStable WaveClean WaveExact OrbitBand MaskCapacity

def order (δ : ℝ) := ⌈4/δ⌉₊
def allowance (C δ : ℝ) := fee C (2*order δ)

theorem parameters {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) :
    4 ≤ order δ * δ ∧ order δ * δ ≤ 5 := by
  refine ⟨(div_le_iff₀ hd).mp (Nat.le_ceil _),?_⟩
  have hh : (order δ:ℝ) < 4/δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht := mul_lt_mul_of_pos_right hh hd
  rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at ht
  linarith only [ht,hl]

theorem stable {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ) (hl : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q →
      ∃ S ⊆ D ∪ A, (((D ∪ A) \ S).card:ℝ) ≤ allowance C δ * scale N ∧
        ∀ z : ℂ, ‖z‖ = 1 → LinearIndependent ℂ (columns q S z δ) ∧
          ∀ a : ℕ → ℂ, δ * mainTerm q S a ≤ 20*energy q S a z δ ∧
            energy q S a z δ ≤ 8*δ*mainTerm q S a := by
  let H := order δ
  filter_upwards [WaveClean.bound hc,ArcLength.fixed (2*H+1),ArcBand.odd] with N h hh ho
  intro D A hs ht q hz hb
  have ha := h D A hs ht q hz hb (2*H) fun j hj =>
    hh j (mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))
  refine ⟨keep q (2*H) D A,WaveClean.subset _ _ _ _,?_,?_⟩
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ha
    intro x hx
    by_contra he
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
  intro z hZ
  obtain ⟨h₁,h₂⟩ := parameters hd hl
  have hp := (ho q hb).1
  have hu := free q (2*H) D A
  exact ⟨WaveRank.independent hu hp hZ hd h₁ h₂,fun a =>
    ⟨WaveStable.lower hu hp hZ hd h₁ h₂ a,WaveStable.upper hu hp hZ hd h₁ a⟩⟩

theorem deficit {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ) (hl : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ U ⊆ D ∪ A, (U.card:ℝ) ≤ dimension q U z δ + allowance C δ * scale N := by
  filter_upwards [stable hc hd hl] with N h
  intro D A hs ht q hz hb z hZ U hu
  obtain ⟨S,hS,hc',hf⟩ := h D A hs ht q hz hb
  have he (V : Finset ℕ) (hv : V ⊆ S) : dimension q V z δ = V.card := by
    have hw : LinearIndependent ℂ (columns q V z δ) :=
      (hf z hZ).1.comp (fun x : ↥V => (⟨x.val,hv x.property⟩ : ↥S))
        (fun x y hxy => Subtype.ext (congrArg (fun t : ↥S => t.val) hxy))
    exact (finrank_span_eq_card hw).trans (Fintype.card_coe _)
  have hi : (U \ S).card ≤ ((D ∪ A) \ S).card :=
    card_le_card (sdiff_subset_sdiff hu (Subset.refl _))
  have hj := (he (U ∩ S) inter_subset_right).symm.le.trans
    (WaveRank.mono (q:=q) (z:=z) (δ:=δ) inter_subset_left)
  have hk := add_le_add (Nat.cast_le (α:=ℝ) |>.mpr hj) ((Nat.cast_le.mpr hi).trans hc')
  rw [← Nat.cast_add,add_comm,card_sdiff_add_card_inter] at hk
  exact hk

end
end WaveTarget
