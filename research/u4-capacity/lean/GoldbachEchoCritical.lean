import GoldbachEchoLarge
import GoldbachEchoBand

/-!
# A mean discrepancy at exactly the target scale
-/

namespace EchoCritical
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoShape EchoPairs EchoBand

variable {N : ℕ} {D A : Finset ℕ} {b : ℝ}

def defect (N : ℕ) (D A : Finset ℕ) (p a : ℕ) :=
  |scaled A (after N D A) p a - (D.card:ℝ)*volume N|

theorem compare (h : Ready N)
    (hs : Shape N D A) (a : ℕ → ℕ) (hb : 0 ≤ b)
    (he : b*(shell N).card*((D.card:ℝ)*volume N) ≤ ∑ p ∈ shell N, defect N D A p (a p)) :
    (b*(shell N).card)^2 * ((D.card:ℝ)*volume N) ≤ (2*width N^2)^2 := by
  have hv : 1 ≤ ⌊width N⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (Real.one_le_sqrt.mpr (by exact_mod_cast h.nat : (1:ℝ) ≤ N)).trans
      (h.wide.trans (div_le_self h.hp.le (by norm_num))))
  have hw : ((⌊width N⌋₊:ℕ):ℝ) ≤ width N := Nat.floor_le h.hp.le
  have hp : shell N ⊆ (⌊width N⌋₊).primesLE := sdiff_subset
  have ht : (N:ℝ)+((⌊width N⌋₊:ℕ):ℝ)^2 ≤ 2*width N^2 := by
    linarith only [h.sq,pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht 2)
  unfold defect volume at he
  rw [hs.2.2.1,← EchoShape.size hs] at he
  unfold volume
  rw [hs.2.2.1,← EchoShape.size hs]
  exact EchoLarge.costly (added hs) (inclusion hs) h.nat hv hp (by positivity) a he

theorem price (h : Ready N) {k : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b)
    (he : (b*(shell N).card)^2 * (k*volume N) ≤ (2*width N^2)^2) :
    b^2 * k ≤ 256 * scale N := by
  have hl := h.hl
  have hw := h.hp
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.nat
  have hh : (b*(width N/(4*log N)))^2 * (k*((N:ℝ)/(4*log N))) ≤ (2*width N^2)^2 :=
    (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h.enough hb) 2)
      (mul_le_mul_of_nonneg_left h.many hk) (by positivity) (sq_nonneg _)).trans he
  have h₁ : b^2*k*N ≤ 256 * width N^2 * log N^3 := by
    field_simp at hh
    linarith only [hh]
  apply le_of_mul_le_mul_right _ hn
  refine h₁.trans_eq ?_
  unfold width scale
  field_simp

theorem discrepancy (h : Ready N) (hs : Shape N D A) (a : ℕ → ℕ) (hb : 0 ≤ b)
    (he : b*(shell N).card*((D.card:ℝ)*volume N) ≤ ∑ p ∈ shell N, defect N D A p (a p)) :
    b^2 * D.card ≤ 256 * scale N :=
  price h (Nat.cast_nonneg _) hb (compare h hs a hb he)

def good (N : ℕ) (D A : Finset ℕ) := (shell N).filter fun p =>
  ∀ a : ℕ, defect N D A p a < (D.card:ℝ)*volume N/2

theorem most (h : Ready N) (hs : Shape N D A)
    (hk : 4096 * scale N < D.card) :
    (shell N).card < 2 * (good N D A).card := by
  by_contra! ht
  let B := shell N \ good N D A
  have hx : (shell N).card ≤ 2*B.card := by
    have ho : B.card + (good N D A).card = (shell N).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have hg (p : ℕ) : ∃ a, p ∈ B → (D.card:ℝ)*volume N/2 ≤ defect N D A p a := by
    by_cases hp : p ∈ B
    · obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      have hh : ¬∀ a, defect N D A p a < (D.card:ℝ)*volume N/2 :=
        fun hu => hn (mem_filter.mpr ⟨hp,hu⟩)
      push Not at hh
      obtain ⟨a,ha⟩ := hh
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h₀ => (hp h₀).elim⟩
  choose a ha using hg
  have hh : (1/4:ℝ)*(shell N).card*((D.card:ℝ)*volume N) ≤
      ∑ p ∈ shell N, defect N D A p (a p) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show B ⊆ shell N from sdiff_subset)
      (fun _ _ _ => abs_nonneg _))
    refine le_trans ?_ (sum_le_sum ha)
    rw [sum_const,nsmul_eq_mul]
    have hv : (shell N).card ≤ (2:ℝ)*B.card := by exact_mod_cast hx
    have hu : 0 ≤ volume N := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ (D.card:ℝ)*volume N by positivity)]
  linarith only [discrepancy h hs a (by norm_num) hh,hk]

end
end EchoCritical
