import GoldbachShiftPeel

/-!
# A large set contains a subfamily internally supported by grids and square neighbours
-/

namespace ShiftLocal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftCode ShiftAnchor ShiftSlice FanBudget FanScreen TileBlock TilePartition TileSupply TileSize RootLengths RootPacking MaskCapacity ShiftPeel ShiftGeometry

variable {C c B : ℝ} {k N : ℕ} {W A : Finset ℕ} {tag : ℕ → ℕ}

def placed (C : ℝ) (N : ℕ) (tag : ℕ → ℕ) (V : Finset ℕ) (x : ℕ) :=
  ∃ b, Grid (rows C N) (depth N) V b ∧ uniform tag b ∧ x ∈ cells b

def firm (C : ℝ) (N k : ℕ) (tag : ℕ → ℕ) (V : Finset ℕ) :=
  ∀ x ∈ V, k ≤ (around Nat.minFac other V x).card ∧ k ≤ (around other Nat.minFac V x).card ∧
    placed C N tag V x

def spare (C : ℝ) (N k : ℕ) :=
  ∀ V ⊆ catalog C N, ∀ H, ordered H V →
    (((V.filter (thin Nat.minFac other k H)).card:ℝ) +
      ((V.filter (thin other Nat.minFac k H)).card:ℝ)) ≤ dust N

theorem choose_table {W A : Finset ℕ} {g : ℕ → ℕ} (hg : ready C N)
    (hw : W ⊆ A) (hu : W ⊆ catalog C N) (ha : palette N g A)
    (h : log N^2 * log (log N) * cost N < (W.card:ℝ)) :
    ∃ b, Grid (rows C N) (depth N) W b ∧ uniform g b := by
  have he : ∑ i ∈ A.image g, ((W.filter fun a => g a = i).card:ℝ) = W.card := by
    have hj : ∀ a ∈ W, g a ∈ A.image g := fun _ hx => mem_image_of_mem g (hw hx)
    simpa using sum_fiberwise_of_maps_to hj (fun _ => (1:ℝ))
  have hh : ∑ _i ∈ A.image g, cost N < ∑ i ∈ A.image g,
      ((W.filter fun a => g a = i).card:ℝ) := by
    rw [he,sum_const,nsmul_eq_mul]
    have hp : 0 ≤ cost N := by have := log_natCast_nonneg N;unfold ShiftGeometry.cost;positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha hp) h
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt hh
  obtain ⟨b,hb⟩ := ShiftGeometry.find hg ((filter_subset _ _).trans hu) hi
  exact ⟨b,hb.mono (filter_subset _ _),i,fun a ha => (mem_filter.mp (hb.2.2.2 ha)).2⟩

theorem extract (hg : ready C N) (hs : spare C N k)
    (hw : W ⊆ A) (hu : W ⊆ catalog C N) (hm : palette N tag A)
    (h : log N^2 * log (log N) * cost N + dust N < (W.card:ℝ)) :
    ∃ V ⊆ W, V.Nonempty ∧ firm C N k tag V := by
  by_contra! he
  let P := fun x V => (around Nat.minFac other V x).card < k ∨
    (around other Nat.minFac V x).card < k ∨ ¬placed C N tag V x
  have hp : ∀ V ⊆ W, V.Nonempty → ∃ x ∈ V, P x V := by
    intro V hv hn
    by_contra! hn'
    apply he V hv hn
    intro x hx
    have hh := hn' x hx
    simp only [P,not_or,not_lt,not_not] at hh
    exact hh
  obtain ⟨H,ho,hH⟩ := schedule P W hp
  let R := W.filter (thin Nat.minFac other k H)
  let S := W.filter (thin other Nat.minFac k H)
  let U := W \ (R ∪ S)
  have ht : ((R ∪ S).card:ℝ) ≤ dust N := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le R S)
    rw [Nat.cast_add] at hh
    exact hh.trans (hs W hu H ho)
  have hb : log N^2 * log (log N) * cost N < (U.card:ℝ) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card_sdiff_add_card (s:=W) (t:=R ∪ S))
    rw [Nat.cast_add] at hh
    unfold U
    linarith only [h,hh,ht]
  have hi : U ⊆ W := sdiff_subset
  obtain ⟨b,hb',hc⟩ := choose_table hg (hi.trans hw) (hi.trans hu) hm hb
  have hx := hb'.occupied hg.1.2.2.1 hg.1.2.2.2.1
  obtain ⟨x,hx',hsub⟩ := ho _ (hb'.2.2.2.trans hi) hx
  obtain ⟨hxw,hne⟩ := mem_sdiff.mp (hb'.2.2.2 hx')
  rcases hH x hxw with hr|hr|hr
  · exact hne (mem_union_left _ (mem_filter.mpr ⟨hxw,hr⟩))
  · exact hne (mem_union_right _ (mem_filter.mpr ⟨hxw,hr⟩))
  exact hr ⟨b,⟨hb'.1,hb'.2.1,hb'.2.2.1,hsub⟩,hc,hx'⟩

theorem threshold : ∀ᶠ N : ℕ in atTop,
    log N^2 * log (log N) * cost N + 2*dust N ≤ mass N := by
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

end
end ShiftLocal
