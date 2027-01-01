import GoldbachShiftCode

/-!
# The one-sided residue inequalities survive deletion of an entire translated grid
-/

namespace ShiftReserve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode FanResidue RootPacking RootLengths

def bins (q : ℕ) (Z U : Finset ℕ) := selected (fun x => x % q) Z U
def room (N q : ℕ) (U D : Finset ℕ) :=
  ∀ Z, ((bins q Z U).card:ℝ) ≤ (bins q Z D).card + error N
def carries (q : ℕ) (U D : Finset ℕ) (f : ℕ → ℕ) :=
  Set.InjOn f (U : Set ℕ) ∧ ∀ x ∈ U, f x ∈ D ∧ f x ≡ x [MOD q]

variable {N q u : ℕ} {U D A B : Finset ℕ} {f : ℕ → ℕ}

theorem start {C : ℝ} {P : TileCommon.Family} (hs : Shape N D A)
    (hp : packed C N D A P) (hq : q ∈ moduli N) (hu : U ⊆ A) :
    room N q U D := by
  intro Z
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))).trans
    (FanResidue.single hs hp hq (fun x => x % q)
      (fun e he => ((hp.2 _ hq).1.2.2 e he).2.2.1) Z)

theorem holds (h : ∀ x ∈ B, usable N D x u) (hu : u ∈ moves N q) :
    carries q B D (step N u) := by
  constructor
  · intro x hx y hy he
    have := (h x hx).1
    have := (h y hy).1
    unfold step at he
    omega
  exact fun x hx => ⟨(h x hx).2,valid hu (h x hx).1⟩

theorem change_size (h : carries q B D f) (Z : Finset ℕ) :
    (bins q Z (B.image f)).card = (bins q Z B).card := by
  have he : bins q Z (B.image f) = (bins q Z B).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hz⟩ := mem_filter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,rfl⟩
      change y % q ∈ Z
      rw [← (show f y % q = y % q from (h.2 _ hy).2)]
      exact hz
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_image_of_mem _ hy,?_⟩
    change f y % q ∈ Z
    rw [show f y % q = y % q from (h.2 _ hy).2]
    exact he
  rw [he]
  exact card_image_of_injOn (h.1.mono (fun _ hh => (mem_filter.mp hh).1))

theorem split (h : B ⊆ U) (q : ℕ) (Z : Finset ℕ) :
    ((bins q Z (U \ B)).card:ℝ) + (bins q Z B).card = (bins q Z U).card := by
  have he : bins q Z (U \ B) = bins q Z U \ bins q Z B := by
    ext
    simp only [bins,selected,mem_filter,Finset.mem_sdiff]
    tauto
  rw [he]
  exact_mod_cast card_sdiff_add_card_eq_card (show bins q Z B ⊆ bins q Z U from filter_subset_filter _ h)

theorem remove (hr : room N q U D) (hb : B ⊆ U) (h : carries q B D f) :
    room N q (U \ B) (D \ B.image f) := by
  intro Z
  have hd : B.image f ⊆ D := image_subset_iff.mpr fun x hx => (h.2 _ hx).1
  have he := split hd q Z
  rw [change_size h] at he
  linarith only [hr Z,he,split hb q Z]

theorem join {g : ℕ → ℕ} (h : carries q B D f) (hu : carries q U (D \ B.image f) g) :
    carries q (B ∪ U) D (fun x => if x ∈ B then f x else g x) := by
  have hne (x y : ℕ) (hx : x ∈ B) (hy : y ∈ U) : f x ≠ g y := by
    intro he
    exact (mem_sdiff.mp (hu.2 y hy).1).2 (mem_image.mpr ⟨x,hx,he⟩)
  constructor
  · intro x hx y hy he
    change (if x ∈ B then f x else g x) = (if y ∈ B then f y else g y) at he
    obtain hx|hx := mem_union.mp hx <;> obtain hy|hy := mem_union.mp hy
    · rw [ite_eq_left hx,ite_eq_left hy] at he
      exact h.1 hx hy he
    · rw [ite_eq_left hx] at he
      split at he
      · exact h.1 hx (by assumption) he
      · exact False.elim (hne x y hx hy he)
    · rw [ite_eq_left hy] at he
      split at he
      · exact h.1 (by assumption) hy he
      · exact False.elim (hne y x hy hx he.symm)
    · split at he <;> split at he
      · exact h.1 (by assumption) (by assumption) he
      · exact False.elim (hne x y (by assumption) hy he)
      · exact False.elim (hne y x (by assumption) hx he.symm)
      · exact hu.1 hx hy he
  intro x hx
  dsimp only
  split
  · exact h.2 _ (by assumption)
  · have he := hu.2 x ((mem_union.mp hx).resolve_left (by assumption))
    exact ⟨(mem_sdiff.mp he.1).1,he.2⟩

end
end ShiftReserve
