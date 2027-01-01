import GoldbachTileCommon

/-!
# Transfer to distinct deleted primes at every selected modulus
-/

namespace TileLift
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open RootPacking RootLengths TileCommon

def lift (P : Family) (q a : ℕ) : ℕ :=
  if h : ∃ d, (d,a) ∈ P q then h.choose else 0

def Transfer (f : ℕ → ℕ → ℕ) (I D U : Finset ℕ) :=
  (∀ q ∈ I, Set.InjOn (f q) ↑U ∧ ∀ a ∈ U, f q a ∈ D ∧ f q a ≡ a [MOD q]) ∧
    ∀ a ∈ U, Set.InjOn (fun q => f q a) ↑I

variable {C : ℝ} {N q a : ℕ} {D A I U : Finset ℕ} {P : Family}

theorem edge (ha : a ∈ common P I A) (hq : q ∈ I) : (lift P q a,a) ∈ P q := by
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp (hit ha hq)
  have h : ∃ d, (d,y) ∈ P q := ⟨x,he⟩
  change (lift P q y,y) ∈ P q
  rw [lift,dite_eq_left h]
  exact h.choose_spec

theorem maps (hs : Shape N D A) (hp : packed C N D A P) (hi : Menu N I)
    (hu : U ⊆ common P I A) : Transfer (lift P) I D U := by
  constructor
  · intro q hq
    have hm := (hp.2 q (hi.2.1 hq)).1
    constructor
    · intro x hx y hy h
      exact congrArg Prod.snd (hm.1 (edge (hu hx) hq) (edge (hu hy) hq) h)
    · intro a ha
      obtain ⟨hd,_,_,he,_⟩ := meaning hs hp (hi.2.1 hq) (edge (hu ha) hq)
      exact ⟨hd,he⟩
  · intro a ha x hx y hy h
    change lift P x a = lift P y a at h
    by_contra hn
    have he := edge (hu ha) hx
    rw [h] at he
    exact Finset.disjoint_left.mp (hp.1 (hi.2.1 hx) (hi.2.1 hy) hn) he (edge (hu ha) hy)

variable {f : ℕ → ℕ → ℕ} {V : Finset ℕ}

theorem Transfer.restrict (h : Transfer f I D U) (hv : V ⊆ U) : Transfer f I D V :=
  ⟨fun q hq => ⟨(h.1 q hq).1.mono (fun _ hx => hv hx),
    fun a ha => (h.1 q hq).2 a (hv ha)⟩,fun a ha => h.2 a (hv ha)⟩

theorem Transfer.sub (h : Transfer f I D U) (hq : q ∈ I) : U.image (f q) ⊆ D := by
  intro d hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  exact ((h.1 q hq).2 a ha).1

theorem Transfer.size (h : Transfer f I D U) (hq : q ∈ I) :
    (U.image (f q)).card = U.card := card_image_iff.mpr (h.1 q hq).1

theorem Transfer.loss (hs : Shape N D A) (hu : U ⊆ A) (h : Transfer f I D U)
    (hq : q ∈ I) : (D \ U.image (f q)).card = (A \ U).card := by
  have hd := card_sdiff_add_card_eq_card (h.sub hq)
  rw [h.size hq,hs.2.2.1] at hd
  exact Nat.add_right_cancel (hd.trans (card_sdiff_add_card_eq_card hu).symm)

end
end TileLift
