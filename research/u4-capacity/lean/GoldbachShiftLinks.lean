import GoldbachShiftDecay

/-!
# The neighbours of a cell lift to the same two translates
-/

namespace ShiftLinks
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftSlice ShiftGeometry ShiftPair RootPacking RootLengths FanBudget TileBlock TilePartition TileSupply TileSize MaskCapacity ShiftAxis ShiftDecay

def links (k : ℕ) (A D : Finset ℕ) (x d e : ℕ) :=
  ∃ W ⊆ A, x ∈ inner W k ∧ ∀ y ∈ W, ∃ i ∈ D, ∃ j ∈ D, i+x = d+y ∧ j+x = e+y

def abundant (C : ℝ) (N k : ℕ) :=
  (∀ U ⊆ catalog C N, ((U \ inner U k).card:ℝ) ≤ dust N) ∧
    log N^2 * log (log N) * cost N + dust N ≤ mass N

variable {C : ℝ} {N k p q : ℕ} {U A D E F : Finset ℕ} {tag : ℕ → ℕ}

theorem threshold : ∀ᶠ N : ℕ in atTop,
    log N^2 * log (log N) * cost N + dust N ≤ mass N := by
  filter_upwards [ProfileSquares.asymptotics,FanScale.logs.eventually
    (eventually_ge_atTop 3)] with N hn he
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  have hl := zero_lt_one.trans_le hn.2.1
  change 3 ≤ log (log N) at he
  have h : 9*log (log N) ≤ log (log N)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he 2)
      (by linarith only [he] : 0 ≤ log (log N))]
  unfold ShiftGeometry.cost dust mass base frac
  field_simp
  linarith only [h,he]

theorem find (hg : ready C N) (hk : abundant C N k)
    (ha : U ⊆ A) (hu : U ⊆ catalog C N) (hm : palette N tag A) (h : mass N < (U.card:ℝ)) :
    ∃ b, Grid (rows C N) (depth N) (inner U k) b ∧ uniform tag b := by
  let V := inner U k
  have hv : V ⊆ U := filter_subset _ _
  have hb : ((U \ V).card:ℝ) + V.card = U.card := by exact_mod_cast card_sdiff_add_card_eq_card hv
  have hj : ∀ a ∈ V, tag a ∈ A.image tag := fun _ hx => mem_image_of_mem tag (ha (hv hx))
  have he : ∑ i ∈ A.image tag, ((V.filter fun a => tag a = i).card:ℝ) = V.card := by
    simpa using sum_fiberwise_of_maps_to hj (fun _ => (1:ℝ))
  have hh : ∑ _i ∈ A.image tag, cost N < ∑ i ∈ A.image tag,
      ((V.filter fun a => tag a = i).card:ℝ) := by
    rw [he,sum_const,nsmul_eq_mul]
    have hp : 0 ≤ cost N := by have := log_natCast_nonneg N;unfold ShiftGeometry.cost;positivity
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm hp) ?_
    have hh' : ((U \ V).card:ℝ) ≤ dust N := hk.1 U hu
    linarith only [hb,h,hh',hk.2]
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt hh
  obtain ⟨b,hb⟩ := ShiftGeometry.find hg ((filter_subset _ _).trans (hv.trans hu)) hi
  exact ⟨b,hb.mono (filter_subset _ _),i,fun a ha => (mem_filter.mp (hb.2.2.2 ha)).2⟩

theorem lift {W : Finset ℕ} {u v x : ℕ} (hx : x ∈ inner W k) (hw : W ⊆ A)
    (hd : D ⊆ F) (he : E ⊆ F) (hs : ∀ a ∈ W, usable N D a u ∧ usable N E a v) :
    links k A F x (step N u x) (step N v x) := by
  refine ⟨W,hw,hx,fun y hy => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hs y hy
  obtain ⟨⟨h₅,_⟩,h₆,_⟩ := hs x (mem_filter.mp hx).1
  exact ⟨_,hd h₂,_,he h₄,by unfold step;omega,by unfold step;omega⟩

end
end ShiftLinks
