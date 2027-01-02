import GoldbachEchoSpread

/-!
# Removing small prime factors at a single integer sum
-/

namespace EchoClean
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoOffsets EchoShape PrismScale PrismBound

def omitSet (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  (A \ PrismScale.core C N A) ∪ Icc 1 (cutoff N)

def retained (C : ℝ) (N : ℕ) (D A : Finset ℕ) (y : ℕ) :=
  (exactPairs N D A y).filter fun z =>
    z.1 ∉ omitSet C N A ∧ z.2 ∉ omitSet C N A

variable {N y x : ℕ} {C : ℝ} {D A : Finset ℕ}

theorem size (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A →
      ((omitSet C N A).card:ℝ) ≤ 13*tail N := by
  filter_upwards [core_loss hc,PrismScale.ready hc] with N h hn
  intro D A hs ht
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (card_union_le (A \ PrismScale.core C N A) (Icc 1 (cutoff N)))
  rw [Nat.cast_add,Nat.card_Icc,Nat.add_sub_cancel] at hh
  unfold omitSet
  linarith only [hh,h D A hs ht,hn.few]

theorem clean (h : Ready C N) (hx : x ∈ after N D A) (ho : x ∉ omitSet C N A)
    (p : ℕ) (hp : p.Prime) (hv : p ≤ cutoff N) : ¬p ∣ x := by
  rcases mem_union.mp hx with hx|hx
  · have hpr := (mem_filter.mp (mem_sdiff.mp hx).1).2
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact ho (mem_union_right _ (mem_Icc.mpr ⟨hpr.pos,he ▸ hv⟩))
  have hm : x ∈ PrismScale.core C N A :=
    Classical.byContradiction fun hf => ho (mem_union_left _ (mem_sdiff.mpr ⟨hx,hf⟩))
  exact clean_core h (Subset.refl _) x hm _ hp hv

theorem loss (C : ℝ) (N : ℕ) (D A : Finset ℕ) (y : ℕ) :
    count N D A y ≤ (retained C N D A y).card + 2*((omitSet C N A).card:ℝ) := by
  let S := exactPairs N D A y
  let M := omitSet C N A
  let U := S.filter (fun z => z.1 ∈ M)
  let V := S.filter (fun z => z.2 ∈ M)
  have hu : U.card ≤ M.card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1)
    · exact fun _ h => (mem_filter.mp h).2
    intro z hz w hw he
    change z.1 = w.1 at he
    have ha := (mem_filter.mp (mem_filter.mp hz).1).2.trans
      (mem_filter.mp (mem_filter.mp hw).1).2.symm
    rw [he] at ha
    exact Prod.ext he (Nat.add_left_cancel ha)
  have hv : V.card ≤ M.card := by
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.2)
    · exact fun _ h => (mem_filter.mp h).2
    intro z hz w hw he
    change z.2 = w.2 at he
    have ha := (mem_filter.mp (mem_filter.mp hz).1).2.trans
      (mem_filter.mp (mem_filter.mp hw).1).2.symm
    rw [he] at ha
    exact Prod.ext (Nat.add_right_cancel ha) he
  have hi : S ⊆ retained C N D A y ∪ (U ∪ V) := by
    intro z hz
    by_cases h₁ : z.1 ∈ M
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h₁⟩))
    by_cases h₂ : z.2 ∈ M
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,h₂⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hz,h₁,h₂⟩)
  have hh := (card_le_card hi).trans (card_union_le _ _)
  have hj := card_union_le U V
  have h : S.card ≤ (retained C N D A y).card + 2*M.card := by omega
  change (S.card:ℝ) ≤ (retained C N D A y).card + 2*(M.card:ℝ)
  exact_mod_cast h

theorem even (h : Ready C N) (h₂ : 2 ≤ cutoff N)
    (he : (retained C N D A y).Nonempty) : Even y := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨hz,hx,hu⟩ := mem_filter.mp hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  have hp := clean h (D:=D) (mem_union_right _ ha) hx 2 Nat.prime_two h₂
  have hq := clean h hb hu 2 Nat.prime_two h₂
  rw [even_iff_two_dvd]
  omega

end
end EchoClean
