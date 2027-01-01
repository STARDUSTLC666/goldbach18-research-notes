import GoldbachWaveTail

/-!
# Counting all collisions among the short dyadic translates of two columns
-/

namespace WavePrune
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSplit OrbitCount OrbitSieve WaveUnits ArcMatch MaskCapacity ProfileDivisors

def cuts (q H : ℕ) (X Y : Finset ℕ) :=
  (links q X Y).image Prod.fst ∪ (Icc 1 H).biUnion fun j =>
    (pairs (2^j) q X Y false).image Prod.fst ∪
    (pairs (2^j) q X Y true).image Prod.fst

def Clean (q H : ℕ) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x.Coprime q) ∧
  ∀ x ∈ S, ∀ y ∈ S, ¬clash q y x ∧
    ∀ j ∈ Icc 1 H, ¬((2^j*x) ≡ y [MOD q]) ∧ ¬q ∣ (2^j*x+y)

theorem avoid {q H x y : ℕ} {X Y : Finset ℕ}
    (hx : x ∈ X) (hy : y ∈ Y) (he : x ∉ cuts q H X Y) :
    ¬clash q y x ∧ ∀ j ∈ Icc 1 H, ¬((2^j*x) ≡ y [MOD q]) ∧ ¬q ∣ (2^j*x+y) := by
  constructor
  · exact fun h => he (mem_union_left _ (mem_image.mpr
      ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩,rfl⟩))
  intro j hj
  constructor
  · intro h
    apply he
    refine mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_union_left _ (mem_image.mpr
      ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩,rfl⟩)⟩)
    exact h
  intro h
  apply he
  refine mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_union_right _ (mem_image.mpr
    ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩,rfl⟩)⟩)
  exact h

def price (C : ℝ) (H : ℕ) := 36*kappa C + (H:ℝ)*(2*ArcCount.constant C)

theorem cost {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X Y : Finset ℕ, Side D A X → Side D A Y → ∀ q : ℕ, 1 ≤ q → q ≤ N → Odd q →
      ∀ H : ℕ, (∀ j ∈ Icc 1 H, 2^j ≤ level N ^ 3) →
        (q.totient:ℝ)*(cuts q H X Y).card ≤ price C H*N*base N := by
  filter_upwards [OrbitAverage.internal hc,ArcCount.full hc] with N h ha
  intro D A hs ht X Y hx hy q hq hl ho H hm
  let V := fun j => (pairs (2^j) q X Y false).image Prod.fst ∪
    (pairs (2^j) q X Y true).image Prod.fst
  have hp (j : ℕ) (hj : j ∈ Icc 1 H) :
      (q.totient:ℝ)*(V j).card ≤ 2*ArcCount.constant C*N*base N := by
    have hh := ha D A hs ht X hx Y hy q hq hl ho j (mem_Icc.mp hj).1 (hm j hj)
    have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_union_le
      ((pairs (2^j) q X Y false).image Prod.fst)
      ((pairs (2^j) q X Y true).image Prod.fst)).trans
      (Nat.add_le_add card_image_le card_image_le))
    rw [Nat.cast_add] at hi
    refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    exact (add_le_add (hh false) (hh true)).trans_eq (by ring)
  have hh : (cuts q H X Y).card ≤ (links q X Y).card + ∑ j ∈ Icc 1 H, (V j).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_biUnion_le)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_add,Nat.cast_sum] at hi
  refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans ?_
  rw [mul_add,mul_sum]
  refine (add_le_add (h D A hs ht X hx Y hy q hq) (sum_le_sum hp)).trans_eq ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,price]
  ring

end
end WavePrune
