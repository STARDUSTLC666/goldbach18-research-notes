import GoldbachTileAverage

/-!
# Disjointness charges each off-diagonal congruence at most once
-/

namespace TileAggregate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts OrbitCount OrbitPhase OrbitSquare SignalLift

variable {N m p : ℕ} {D A X Y : Finset ℕ} {T : Finset Table} {F G : Blocks}

theorem charge {α : Type} [DecidableEq α] {H : Table → Finset α} {U : Finset α}
    (hd : (T:Set Table).PairwiseDisjoint H) (hs : ∀ b ∈ T, H b ⊆ U) :
    (∑ b ∈ T, ((H b).card:ℝ)) ≤ U.card := by
  rw [← Nat.cast_sum,← card_biUnion hd]
  exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr hs))

theorem links_sum (hf : Part N m X T F) (hg : Part N m Y T G) (p : ℕ) :
    (∑ b ∈ T, ((links p (F b) (G b)).card:ℝ)) ≤ (links p X Y).card := by
  apply charge
  · intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp (hf.separate hb hc hbc)
      (mem_product.mp (mem_filter.mp he).1).1 (mem_product.mp (mem_filter.mp he').1).1
  · intro b hb e he
    obtain ⟨ht,hd⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨product_subset_product (hf.sub hb) (hg.sub hb) ht,hd⟩

theorem lost_sum (hf : Part N m X T F) (p : ℕ) :
    (∑ b ∈ T, ((losses p (F b)).card:ℝ)) ≤ (losses p X).card := by
  apply charge
  · intro b hb c hc hbc
    exact (show Disjoint (F b) (F c) from hf.separate hb hc hbc).mono
      (filter_subset _ _) (filter_subset _ _)
  · exact fun _ hb => filter_subset_filter _ (hf.sub hb)

theorem entry (p : ℕ) [NeZero p] (X Y : Finset ℕ) :
    |lane Y p (fun _ => 1) X - p.totient * ((X ∩ Y).card:ℝ)| ≤
      p.totient * ((links p X Y).card:ℝ) + p.totient * ((losses p Y).card:ℝ) := by
  refine (abs_sub_le _ ((p.totient:ℝ) * (X ∩ eligible Y p).card) _).trans
    (add_le_add (OrbitPhase.approximate Y p (fun _ => norm_one) X) ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (WaveUnits.count X Y p) (Nat.cast_nonneg _)

theorem all_entries (hf : Part N m X T F) (hg : Part N m Y T G) (p : ℕ) [NeZero p] :
    ∑ b ∈ T, |lane (G b) p (fun _ => 1) (F b) - p.totient * (((F b ∩ G b).card):ℝ)| ≤
      p.totient * ((links p X Y).card:ℝ) + p.totient * ((losses p Y).card:ℝ) := by
  have h := sum_le_sum (s:=T) fun b _ => entry p (F b) (G b)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (links_sum hf hg p) (by positivity))
    (mul_le_mul_of_nonneg_left (lost_sum hg p) (by positivity)))

theorem error {X Y : Finset ℕ} (h : Disjoint X Y) (p : ℕ) [NeZero p] :
    |unweighted p Y X - p.totient * ((X.card:ℝ)+Y.card)| ≤
      |lane Y p (fun _ => 1) Y - p.totient * (((Y ∩ Y).card):ℝ)| +
      |lane Y p (fun _ => 1) X - p.totient * (((X ∩ Y).card):ℝ)| +
      |lane X p (fun _ => 1) Y - p.totient * (((Y ∩ X).card):ℝ)| +
      |lane X p (fun _ => 1) X - p.totient * (((X ∩ X).card):ℝ)| := by
  rw [← standard,OrbitSquare.expand,inter_self,inter_self,
    disjoint_iff_inter_eq_empty.mp h,disjoint_iff_inter_eq_empty.mp h.symm,card_empty,
    Nat.cast_zero,mul_zero,sub_zero,sub_zero]
  rw [abs_le]
  constructor <;> linarith [le_abs_self (lane Y p (fun _ => 1) Y - p.totient * (Y.card:ℝ)),
    neg_le_abs (lane Y p (fun _ => 1) Y - p.totient * (Y.card:ℝ)),
    le_abs_self (lane X p (fun _ => 1) X - p.totient * (X.card:ℝ)),
    neg_le_abs (lane X p (fun _ => 1) X - p.totient * (X.card:ℝ)),
    le_abs_self (lane Y p (fun _ => 1) X),neg_le_abs (lane Y p (fun _ => 1) X),
    le_abs_self (lane X p (fun _ => 1) Y),neg_le_abs (lane X p (fun _ => 1) Y)]

end
end TileAggregate
