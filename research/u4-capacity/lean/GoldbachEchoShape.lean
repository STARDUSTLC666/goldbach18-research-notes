import GoldbachPrismCover

/-!
# The two sets used in the reflected counts
-/

namespace EchoShape
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

def after (N : ℕ) (D A : Finset ℕ) := (original N \ D) ∪ A
def volume (N : ℕ) : ℝ := (original N).card

variable {N : ℕ} {D A : Finset ℕ}

theorem before (N : ℕ) : original N ⊆ range N :=
  fun _ hx => mem_range.mpr (mem_Ioo.mp (mem_filter.mp hx).1).2

theorem deletion (hs : Shape N D A) : D ⊆ original N := by
  intro x hx
  obtain ⟨hp,hx⟩ := hs.1 x hx
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp.one_lt,hx⟩,hp⟩

theorem added (hs : Shape N D A) : A ⊆ range N :=
  fun x hx => mem_range.mpr (hs.2.1 x hx).2.1

theorem inclusion (hs : Shape N D A) : after N D A ⊆ range N :=
  union_subset (sdiff_subset.trans (before N)) (added hs)

theorem separate (hs : Shape N D A) : Disjoint (original N \ D) A := by
  refine disjoint_left.mpr fun x hx ha => ?_
  exact (hs.2.1 x ha).2.2 (mem_filter.mp (mem_sdiff.mp hx).1).2

theorem size (hs : Shape N D A) : (after N D A).card = (original N).card := by
  rw [after,card_union_of_disjoint (separate hs),← hs.2.2.1]
  exact card_sdiff_add_card_eq_card (deletion hs)

theorem avoids (hs : Shape N D A) {a x : ℕ} (ha : a ∈ A) (hx : x ∈ after N D A) :
    a + x ≠ N := hs.2.2.2 _ (mem_union_right _ ha) _ hx

theorem plentiful : ∀ᶠ N : ℕ in atTop, (N:ℝ)/(4*log N) ≤ volume N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually pi_bounds,
    ProfileSquares.asymptotics,RareCut.slow 1 4] with N hp hn hl
  have hL := hn.2.1
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  have h₂ := Real.sqrt_le_self_iff.mpr (Or.inr h₁)
  rw [pow_one] at hl
  change (N:ℝ)/(2*log N) ≤ (primes N).card ∧
    ((primes N).card:ℝ) ≤ 2*N/log N at hp
  rw [primes,Nat.floor_natCast] at hp
  have hm : N.primesLE ⊆ insert N (original N) := by
    intro n hm
    obtain ⟨hx,hpr⟩ := Nat.mem_primesLE.mp hm
    exact mem_insert.mpr (hx.eq_or_lt.imp_right fun ht =>
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpr.one_lt,ht⟩,hpr⟩)
  have hb := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hm).trans (card_insert_le _ _))
  rw [Nat.cast_add,Nat.cast_one] at hb
  have hx := (div_le_iff₀ (by positivity : 0 < 2*log N)).mp (hp.1.trans hb)
  rw [volume,div_le_iff₀ (by positivity)]
  linarith only [hx,hl,h₂]

end
end EchoShape
