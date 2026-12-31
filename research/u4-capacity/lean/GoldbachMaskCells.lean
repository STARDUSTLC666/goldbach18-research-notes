import GoldbachMaskCompare

/-!
# After the same filter, every sufficiently populated cell still has many balanced additions
-/

namespace MaskCells
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open MaskCompare BranchTable BranchPrune BranchPacking PeelRows SparseBalanced
  PairedAsymptotic CommonErrors FreeRich
open LocalTransfer (slice)

def pool (C : ℝ) (N : ℕ) (A : Finset ℕ) (J : Marks) :=
  keep N (balanced (extra C) N A) J

def valid (C : ℝ) (N : ℕ) (D A U : Finset ℕ) (J : Marks) : Prop :=
  U ⊆ keep N D J ∧ ∀ d ∈ U, d ∉ blockedSet C N A

def shared (C : ℝ) (N : ℕ) (D A U : Finset ℕ) (J : Marks) : Prop :=
  ∀ p ∈ primes N, ∀ n : ℕ, ∀ q ∈ nextPrimes N U p n, ∀ u : ℕ, ¬q ∣ u →
    ((cell (keep N D J) p n q u).card:ℝ) < 2*((cell (pool C N A J) p n q u).card:ℝ)

theorem supply {C : ℝ} {N p q x : ℕ} {D A : Finset ℕ} {J : Marks}
    (hs : Shape N D A) (hd : x ∈ D) (hx : x ∉ blockedSet C N A)
    (hl : 44 ≤ log N) (hll : 1 ≤ log (log N)) (hp : p ∈ primes N) (hq : q ∈ primes N)
    (hsize : ExplicitCertificates.cutoff N ≤ level N)
    (h : close N (keep N D J) (keep N A J))
    (hb : quota N p q < ((slice (p*q) x (keep N D J)).card:ℝ)) :
    ((slice (p*q) x (keep N D J)).card:ℝ) <
      2*((slice (p*q) x (pool C N A J)).card:ℝ) := by
  have hw := protected_row hs hd hx (by linarith) hll hp hq hsize
  have hc := (abs_le.mp (h _ (Nat.mul_pos (prime hp).pos (prime hq).pos) (short hp hq) x)).2
  have hq' := budget hl hll (prime hp) (prime hq)
  have hi : slice (p*q) x (keep N A J) ⊆
      slice (p*q) x (pool C N A J) ∪ slice (p*q) x (abandoned C N A) := by
    intro a ha
    obtain ⟨ha,hax⟩ := mem_filter.mp ha
    obtain ⟨ha,hj⟩ := mem_filter.mp ha
    by_cases h' : a ∈ balanced (extra C) N A
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h',hj⟩,hax⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,h'⟩,hax⟩)
  have ht : ((slice (p*q) x (keep N A J)).card:ℝ) ≤
      ((slice (p*q) x (pool C N A J)).card:ℝ) + ((slice (p*q) x (abandoned C N A)).card:ℝ) := by
    exact_mod_cast (card_le_card hi).trans (card_union_le _ _)
  linarith only [ht,hb,hc,hq',hw]

theorem dense {C : ℝ} {N : ℕ} {D A U : Finset ℕ} {J : Marks}
    (hs : Shape N D A) (hl : 44 ≤ log N) (hll : 1 ≤ log (log N))
    (hsize : ExplicitCertificates.cutoff N ≤ level N)
    (h : close N (keep N D J) (keep N A J)) (hv : valid C N D A U J) :
    shared C N D A U J := by
  intro p hp n q hq u hu
  obtain ⟨hq,hne,_,ha⟩ := mem_filter.mp hq
  have hh := ((show 0 ≤ rate N/(p*q:ℕ) by unfold rate; positivity).trans
    (quota_lower (by linarith) hll (prime hp) (prime hq))).trans_lt (ha u hu)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp hh)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨hx',h₃⟩ := mem_filter.mp h₁
  have hcop := (Nat.coprime_primes (prime hp) (prime hq)).mpr hne.symm
  have h₄ (S : Finset ℕ) := classes hcop h₃ h₂ S
  have hi : cell U p n q u ⊆ cell (keep N D J) p n q u :=
    filter_subset_filter _ (filter_subset_filter _ hv.1)
  have hb := (ha u hu).trans_le (Nat.cast_le.mpr (card_le_card hi))
  rw [h₄,h₄]
  rw [h₄] at hb
  exact supply hs (mem_filter.mp (hv.1 hx')).1 (hv.2 x hx') hl hll hp hq hsize h hb

end
end MaskCells
