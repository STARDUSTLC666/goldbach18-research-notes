import GoldbachShiftSlice

/-!
# Use the narrower band of prime factors to pay for two simultaneous lifts
-/

namespace ShiftGeometry
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileSize TileRange TileBlock TileExtract TilePartition TileSupply FanScale FanBudget ShiftSlice ProfileTransfer

def cost (N : ℕ) := 3 * N / log N ^ 11
def radius (C : ℝ) (N : ℕ) := upper ((C-3)+1) N

variable {C : ℝ} {N : ℕ}

theorem radius_eq (hl : 1 ≤ log N) :
    radius C N = sqrt N * (log N)^(C+2) := by
  rw [radius,show C-3+1 = C+2-4 by ring]
  exact (basic hl).2

theorem band (C : ℝ) (N : ℕ) :
    catalog C N = balanced (C-3) N (Icc 2 N) := by
  unfold catalog FanPool.pool balanced
  rw [show C+2-4 = C-3+1 by ring]

theorem boundary (C : ℝ) (hl : 1 ≤ log N) :
    3*radius C N*(radius C N / TileSize.price C N) = cost N := by
  have hp := zero_lt_one.trans_le hl
  have he : TileSize.price C N = ((log N)^(C+2))^2 * (log N)^11 := by
    rw [TileSize.price,show width C = (C+2)*↑(2:ℕ) + ↑(11:ℕ) by unfold width;norm_num;ring,
      Real.rpow_add_natCast hp.ne', Real.rpow_mul_natCast hp.le]
  rw [he,radius_eq hl,cost]
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]

def ready (C : ℝ) (N : ℕ) :=
  good C N ∧ 0 < radius C N ∧ (rows C N:ℝ) ≤ radius C N / TileSize.price C N ∧
    depth N * TileSize.price C N ^ rows C N ≤ radius C N / TileSize.price C N ∧
    log N ^ 2 * log (log N) * cost N ≤ ShiftSlice.mass N

theorem geometry (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ready C N := by
  filter_upwards [TileRange.eventual hc,ProfileSquares.asymptotics,
    TwistLevels.logpower 1 (8*width C),RareCut.slow 2 1,
    FanScale.logs.eventually (eventually_ge_atTop 2)] with N hg hn ha hu he
  have hl := hg.1
  have hp := zero_lt_one.trans_le hl
  have hx : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  have hy : 0 < depth N := hg.2.2.2.1
  rw [pow_one] at ha
  obtain ⟨_,h₁,_,h₂⟩ := control hc hl hg.2.1 ha
  have hd : log N ≤ depth N := by rw [one_mul] at hu;exact le_sqrt_of_sq_le hu
  have hb : 1 ≤ TileSize.price C N := one_le_rpow hl (zero_le_one.trans (wide hc))
  have hw := zero_lt_one.trans_le hb
  have ht : sqrt N ≤ radius C N := by
    rw [radius_eq hl]
    exact le_mul_of_one_le_right (sqrt_nonneg _) (one_le_rpow hl (by positivity))
  have h₃ : depth N * TileSize.price C N ^ rows C N ≤ radius C N / TileSize.price C N := by
    have hs : TileSize.price C N ^ (rows C N+1) ≤ depth N := by
      apply (Real.log_le_log_iff (by positivity) hy).mp
      rw [Real.log_pow,depth,log_sqrt (sqrt_nonneg _),log_sqrt (Nat.cast_nonneg _),
        TileSize.price,log_rpow hp,Nat.cast_add,Nat.cast_one]
      linarith only [h₂]
    rw [le_div_iff₀ hw,mul_assoc,← pow_succ]
    exact (mul_le_mul_of_nonneg_left hs hy.le).trans
      ((Real.mul_self_sqrt (sqrt_nonneg _)).trans_le ht)
  refine ⟨hg,lt_of_lt_of_le (by positivity) ht,(h₁.trans hd).trans
    ((le_mul_of_one_le_right hy.le (one_le_pow₀ hb)).trans h₃),h₃,?_⟩
  change 2 ≤ log (log N) at he
  unfold cost ShiftSlice.mass MaskCapacity.base frac
  field_simp
  nlinarith only [he]

theorem find {U : Finset ℕ} (hg : ready C N)
    (hu : U ⊆ catalog C N) (h : cost N < (U.card:ℝ)) :
    ∃ b, Grid (rows C N) (depth N) U b := by
  obtain ⟨ha,hz,hr,hs,_⟩ := hg
  have hb := ha.2.2.2.2.2.2.1
  let V := vertices (C-3) N
  let E := edges V U
  have hv : (V.card:ℝ) ≤ radius C N := by
    simp only [V,vertices,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le hz.le
  have he : E ⊆ V ×ˢ V := filter_subset _ _
  rw [ShiftGeometry.band] at hu
  have hm : 3*radius C N*(radius C N / TileSize.price C N) < (E.card:ℝ) := by
    rw [boundary C ha.1]
    exact h.trans_le (Nat.cast_le.mpr ((card_le_card (encode hu)).trans card_image_le))
  obtain ⟨X,Y,hx,hy,hh⟩ := TileGrow.rectangle hz hb hv he hm hr hs
  obtain ⟨Y',hs',hy'⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hy)
  have hh : X ×ˢ Y' ⊆ E := (product_subset_product (Subset.refl X) hs').trans hh
  refine ⟨(X,Y'),hx,hy',fun e he => (mem_filter.mp (hh he)).2.1,?_⟩
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact (mem_filter.mp (hh he)).2.2

theorem select {W A : Finset ℕ} {g : ℕ → ℕ} (hg : ready C N)
    (hw : W ⊆ A) (hu : W ⊆ catalog C N) (ha : palette N g A)
    (h : ShiftSlice.mass N < (W.card:ℝ)) :
    ∃ b, Grid (rows C N) (depth N) W b ∧ uniform g b := by
  have he : ∑ i ∈ A.image g, ((W.filter fun a => g a = i).card:ℝ) = W.card := by
    have hj : ∀ a ∈ W, g a ∈ A.image g := fun _ hx => mem_image_of_mem g (hw hx)
    simpa using sum_fiberwise_of_maps_to hj (fun _ => (1:ℝ))
  have hh : ∑ _i ∈ A.image g, cost N < ∑ i ∈ A.image g,
      ((W.filter fun a => g a = i).card:ℝ) := by
    rw [he,sum_const,nsmul_eq_mul]
    have hp : 0 ≤ cost N := by have := log_natCast_nonneg N;unfold cost;positivity
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right ha hp).trans hg.2.2.2.2) h
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt hh
  obtain ⟨b,hb⟩ := ShiftGeometry.find hg ((filter_subset _ _).trans hu) hi
  exact ⟨b,hb.mono (filter_subset _ _),i,fun a ha => (mem_filter.mp (hb.2.2.2 ha)).2⟩

end
end ShiftGeometry
