import GoldbachShiftGeometry

/-!
# Two distinct exact translations of the same grid
-/

namespace ShiftPair
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftSlice ShiftGeometry RootPacking RootLengths FanBudget TileBlock TilePartition TileSupply TileSize MaskCapacity

def pattern (N p q : ℕ) (f g : ℕ → ℕ) (b : Table) :=
  ∃ u ∈ moves N p, ∃ v ∈ moves N q, v ≠ u ∧
    ∀ a ∈ cells b, f a + N = a+u ∧ g a + N = a+v

def twinned (C : ℝ) (N p q : ℕ) (U D E : Finset ℕ)
    (tag f g : ℕ → ℕ) (T : Finset Table) :=
  Tiling (rows C N) (depth N) tag U T ∧
    carries p (cover T) D f ∧ carries q (cover T) E g ∧ ∀ b ∈ T, pattern N p q f g b

variable {C : ℝ} {N p q : ℕ} {U A D E : Finset ℕ} {f g tag : ℕ → ℕ}
    {T : Finset Table} {b : Table}

theorem pick (hg : ready C N) (hn : 0 < N) (ht : error N ≤ base N ∧ 2*sqrt N ≤ base N)
    (hp : p ∈ moduli N) (hq : q ∈ moduli N)
    (hr : room N p U D) (hs : room N q U E)
    (hd : ∀ d ∈ D, d < N) (he : ∀ e ∈ E, e < N)
    (ha : U ⊆ A) (hu : U ⊆ catalog C N) (hl : ∀ x ∈ U, x < N)
    (hm : palette N tag A) (h : 15*base N < (U.card:ℝ)) :
    ∃ b, Grid (rows C N) (depth N) U b ∧ uniform tag b ∧
      ∃ f g, carries p (cells b) D f ∧ carries q (cells b) E g ∧ pattern N p q f g b := by
  obtain ⟨u,h₁,v,h₂,h₃,W,hw,h₄,h₅⟩ := two hp hq hn ht hr hs hd he hl h
  obtain ⟨b,hb,hb'⟩ := ShiftGeometry.select hg (hw.trans ha) (hw.trans hu) hm h₄
  have hh := hb.2.2.2
  refine ⟨b,hb.mono hw,hb',step N u,step N v,
    holds (fun _ hx => (h₅ _ (hh hx)).1) h₁,holds (fun _ hx => (h₅ _ (hh hx)).2) h₂,
    u,h₁,v,h₂,h₃,?_⟩
  intro a hx
  exact ⟨Nat.sub_add_cancel (h₅ a (hh hx)).1.1,Nat.sub_add_cancel (h₅ a (hh hx)).2.1⟩

def glue (b : Table) (f f' : ℕ → ℕ) (x : ℕ) := if x ∈ cells b then f x else f' x

theorem add {f' g' : ℕ → ℕ}
    (hb : Grid (rows C N) (depth N) U b) (hc : uniform tag b)
    (hf : carries p (cells b) D f) (hg : carries q (cells b) E g) (hp : pattern N p q f g b)
    (ht : twinned C N p q (U \ cells b) (D \ (cells b).image f) (E \ (cells b).image g)
      tag f' g' T) :
    twinned C N p q U D E tag (glue b f f') (glue b g g') (insert b T) := by
  have he : cover (insert b T) = cells b ∪ cover T := biUnion_insert
  refine ⟨ht.1.add hb hc,he.symm ▸ ShiftReserve.join hf ht.2.1,
    he.symm ▸ ShiftReserve.join hg ht.2.2.1,?_⟩
  intro c h
  rcases mem_insert.mp h with rfl|h
  · obtain ⟨u,hu,v,hv,hn,hh⟩ := hp
    refine ⟨u,hu,v,hv,hn,fun a ha => ?_⟩
    simpa only [glue,ite_eq_left ha] using hh a ha
  obtain ⟨u,hu,v,hv,hn,hh⟩ := ht.2.2.2 c h
  refine ⟨u,hu,v,hv,hn,fun a ha => ?_⟩
  have hi : a ∉ cells b := (mem_sdiff.mp ((ht.1.2 _ h).1.2.2.2 ha)).2
  simpa only [glue,ite_eq_right hi] using hh a ha

end
end ShiftPair
