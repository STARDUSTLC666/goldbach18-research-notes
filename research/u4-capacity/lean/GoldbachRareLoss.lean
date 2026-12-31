import GoldbachRareTail

/-!
# Counting deleted ends of ordered prime representations
-/

namespace RareLoss
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareTail RareRange RareEdges ExplicitCertificates BalanceLevels

def lost (D : Finset ℕ) (y : ℕ) := D.filter fun x => (y-x).Prime

def price (C : ℝ) (k : ℕ) := rate C k + 2

theorem positive {C : ℝ} (hc : 0 ≤ C) (k : ℕ) : 0 < price C k := by
  unfold price
  linarith only [RareTail.pos hc k]

theorem incidence (N k : ℕ) (D : Finset ℕ) (y : ℕ) :
    (lost D y).card ≤ (neighbors (band N k) D y).card + cutoff N := by
  let T := (lost D y) \ neighbors (band N k) D y
  have hi : T.card ≤ (Icc 1 (cutoff N)).card := by
    apply card_le_card_of_injOn fun x => y-x
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      obtain ⟨hd,hq⟩ := mem_filter.mp hx
      refine mem_Icc.mpr ⟨hq.pos,?_⟩
      by_contra! hh
      refine hn (mem_filter.mpr ⟨hd,?_⟩)
      intro p hp he
      have hi := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      have hxy : x ≤ y := by have := hq.pos; omega
      have hdiv := (Nat.modEq_iff_dvd' hxy).mp (show x ≡ y [MOD p] from he)
      have heq := (hq.eq_one_or_self_of_dvd _ hdiv).resolve_left hi.2.ne_one
      exact hh.not_ge (heq ▸ hi.1)
    intro x hx z hz he
    change y-x = y-z at he
    have h₁ := (show (y-x).Prime from (mem_filter.mp (Finset.mem_sdiff.mp hx).1).2).pos
    have h₂ := (show (y-z).Prime from (mem_filter.mp (Finset.mem_sdiff.mp hz).1).2).pos
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hi
  have h₀ := card_sdiff_add_card_inter (lost D y) (neighbors (band N k) D y)
  have h₁ := card_le_card (show lost D y ∩ neighbors (band N k) D y ⊆ neighbors (band N k) D y from inter_subset_right)
  unfold T at hi
  omega

theorem cutoff_small : ∀ᶠ N : ℕ in atTop, (cutoff N:ℝ) ≤ scale N := by
  filter_upwards [eventually_ready,RareCut.slow 3 1] with N h ht
  rw [one_mul] at ht
  have hl := zero_lt_one.trans_le h.hl
  have h₁ : (cutoff N:ℝ) ≤ sqrt N := by
    have he := ExplicitCertificates.level h.hn
    push_cast at he
    simp only [← pow_mul] at he
    exact (le_self_pow₀ (by exact_mod_cast (sizes h).1.le) (by decide : 16*2*8 ≠ 0)).trans he
  rw [scale,le_div_iff₀ (by positivity)]
  refine (mul_le_mul h₁ ht (by positivity) (sqrt_nonneg _)).trans ?_
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h.hll)

theorem point {C : ℝ} {N k y : ℕ} (h : (cutoff N:ℝ) ≤ scale N) {D : Finset ℕ}
    (hy : y < N) (hu : y ∉ exceptional C N k D) :
    ((lost D y).card:ℝ) ≤ price C k * scale N := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (incidence N k D y)
  rw [Nat.cast_add] at hh
  have hl : ((neighbors (band N k) D y).card:ℝ) < (rate C k + 1) * scale N :=
    lt_of_not_ge fun he => hu (mem_filter.mpr ⟨mem_range.mpr hy,he⟩)
  unfold price
  linarith only [hh,hl,h]

end
end RareLoss
