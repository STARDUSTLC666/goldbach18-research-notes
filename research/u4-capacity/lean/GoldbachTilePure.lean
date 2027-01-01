import GoldbachTileHazard

/-!
# Exact block energies when no two inputs agree up to sign
-/

namespace TilePure
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileHazard TileParts OrbitCount OrbitPhase SignalLift OrbitSquare

variable {p N m : ℕ} {Q X Y U D A : Finset ℕ} {T : Finset Table} {F G : Blocks}

theorem lane_eq [NeZero p] (hp : p ∈ Q) (hpr : p.Prime) (hu : ∀ x ∈ U, 0 < x)
    (hn : p ∉ hits Q U) (hx : X ⊆ U) (hy : Y ⊆ U) :
    |lane Y p (fun _ => 1) X - p.totient * ((X ∩ Y).card:ℝ)| ≤ 0 := by
  have h₁ : links p X Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := mem_product.mp he
    exact clear hp hu hn (hy h₂) (hx h₁) h
  have h₂ : losses p Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    refine h (Nat.coprime_comm.mp (hpr.coprime_iff_not_dvd.mpr (fun hd => ?_)))
    exact hn (opposite hp (hy ha) (hy ha) (hu _ (hy ha)) (dvd_add hd hd))
  simpa only [h₁,h₂,card_empty,Nat.cast_zero,mul_zero,add_zero] using
    TileAggregate.entry p X Y

theorem identity [NeZero p] (hp : p ∈ Q) (hpr : p.Prime) (hu : ∀ x ∈ X ∪ Y, 0 < x)
    (hn : p ∉ hits Q (X ∪ Y)) (hd : Disjoint X Y) :
    unweighted p Y X = p.totient * ((X.card:ℝ) + Y.card) := by
  have h₁ : X ⊆ X ∪ Y := subset_union_left
  have h₂ : Y ⊆ X ∪ Y := subset_union_right
  have h := TileAggregate.error hd p
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine h.trans ?_
  linarith only [lane_eq hp hpr hu hn h₁ h₁,lane_eq hp hpr hu hn h₁ h₂,
    lane_eq hp hpr hu hn h₂ h₁,lane_eq hp hpr hu hn h₂ h₂]

theorem lower [NeZero p] (hs : Shape N D A) (hf : Part N m A T F) (hg : Part N m D T G)
    (hp : p ∈ Q) (hpr : p.Prime) (hl : 3 ≤ p)
    {b : Table} (hb : b ∈ T) (hn : p ∉ hits Q (F b ∪ G b)) :
    4*(p:ℝ)*m ≤ 3*unweighted p (G b) (F b) := by
  have hu : ∀ x ∈ F b ∪ G b, 0 < x := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (hf.simple _ hb _ hx).1
    exact (hg.simple _ hb _ hx).1
  have hd := (OrbitSquare.disjoint hs).symm.mono (hf.sub hb) (hg.sub hb)
  rw [identity hp hpr hu hn hd,hf.size _ hb,hg.size _ hb,Nat.totient_prime hpr,
    Nat.cast_sub hpr.pos,Nat.cast_one]
  have h : (3:ℝ) ≤ p := by exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) m)]

end
end TilePure
