import GoldbachOrbitEuler

/-!
# One small-factor exclusion for either side of a swap
-/

namespace OrbitDiscard
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ClassParameters MaskCapacity OrbitEuler
open MarkedUniform (levelZ)

def dust (N : ℕ) (U : Finset ℕ) :=
  U.filter fun x => ∃ p ∈ (levelZ N).primesLE, p ∣ x

theorem clean {N : ℕ} {U : Finset ℕ} {x : ℕ} (hx : x ∈ U) (hd : x ∉ dust N U) :
    ∀ p ∈ (levelZ N).primesLE, ¬ p ∣ x :=
  fun p hp h => hd (mem_filter.mpr ⟨hx,p,hp,h⟩)

theorem small {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (levelZ N:ℝ) ≤ 2 * base N ∧ ∀ D A : Finset ℕ,
      Shape N D A → Tests C N D A → ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
      ((dust N U).card:ℝ) ≤ 2 * base N := by
  filter_upwards [ClassParameters.levels,ProfileSquares.asymptotics,scale_bound C,spare]
    with N h hn hb hh
  have hl := hn.2.1
  have hu := PairedAsymptotic.wide_cut hc hl (ExplicitCertificates.level hn.1) hb
  have hz : (levelZ N:ℝ) ≤ lower C N := by
    have hp := Nat.cast_le (α:=ℝ) |>.mpr (show levelZ N ≤ levelZ N ^ 2 from
      le_self_pow₀ h.1 (by decide))
    have hq : (1:ℝ) ≤ levelZ N := by exact_mod_cast h.1
    exact (hp.trans (le_self_pow₀ (hq.trans hp) (by decide : 4 ≠ 0))).trans hu
  have hv := SemiprimeReduction.price hc hl (show (1:ℝ) ≤ N by exact_mod_cast hn.1)
  have hT : 0 ≤ tolerance C N := by unfold tolerance; positivity
  have ht : (levelZ N:ℝ) * (tolerance C N+1) ≤ 2 * base N := by
    have hw := (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ tolerance C N+1)).trans hv.2
    rw [mul_div_assoc] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  refine ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_left hT)).trans ht,?_⟩
  intro D A hs hχ U hU
  let F := fun p => U.filter fun n => p ∣ n
  have hi : dust N U ⊆ (levelZ N).primesLE.biUnion F := by
    intro x hx
    obtain ⟨h₁,p,h₂,h₃⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,h₂,mem_filter.mpr ⟨h₁,h₃⟩⟩
  have hf (p : ℕ) (hp : p ∈ (levelZ N).primesLE) : ((F p).card:ℝ) ≤ tolerance C N+1 := by
    obtain ⟨hlp,hp'⟩ := Nat.mem_primesLE.mp hp
    rcases hU with hd|ha
    · have hx : F p ⊆ {p} := by
        intro x h
        obtain ⟨hu,hv⟩ := mem_filter.mp h
        exact mem_singleton.mpr (((hs.1 x (hd hu)).1.eq_one_or_self_of_dvd p hv).resolve_left
          hp'.ne_one).symm
      exact (Nat.cast_le.mpr (card_le_card hx)).trans (by simpa using hT)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ha))).trans
      (prime_fiber hp' (((Nat.cast_le.mpr hlp).trans hz).trans hv.1)
        (fun d hd => (hs.1 d hd).1) hs.2.2.1 (pass hχ))
  have hn' : (levelZ N).primesLE ⊆ Icc 1 (levelZ N) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨h₂.pos,h₁⟩
  have he := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans card_biUnion_le)
  rw [Nat.cast_sum] at he
  refine (he.trans (sum_le_sum hf)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hn').trans_eq (by simp)))
    (by positivity)).trans ht

end
end OrbitDiscard
