import FlowResource57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {A B : Finset ℕ}

lemma cat_inc (e : A⊆B) (n : ℕ) : catalog A n ⊆ catalog B n := image_mono (fun t => word t n) e

lemma spec_inc (e : A⊆B) (n : ℕ) : special A n ⊆ special B n := by
  have m (b : Bool) : side A n b ⊆ side B n b := by
    intro v h
    obtain ⟨l,r⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨cat_inc e n l,cat_inc e (n+1) r⟩
  exact inter_subset_inter (m false) (m true)

lemma wider (A : Finset ℕ) (h : m≤n) : (catalog A m).card ≤ (catalog A n).card := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans ((Nat.le_add_right _ _).trans (growth A n))

/-- A dichotomy for the binary read stream at *every* sufficiently
large length. No quantitative success prior is needed in the statement. -/
theorem every_length : FullNoRepeat ↔ ∀ n : ℕ, 72≤n → ∃ A : Finset ℕ,
    n^3 ≤ 729*(catalog A n).card ∧ n^2 ≤ 64*(special A n).card := by
  constructor
  · intro z n e
    let a := (n-1)/8
    let b := n/8+1
    let A := times a ∪ times b
    have d : a^3 ≤ (catalog A n).card :=
      ((characterize.mp z a).trans (wider _ (show 8*a+1≤n by unfold a;omega))).trans
        (card_le_card (cat_inc subset_union_left n))
    have y : b^2 ≤ (special A n).card :=
      (many_special (raw_fresh.mp z (6*b)) (show 7*b+1≤n by unfold b;omega)
        (by unfold b;omega)).trans (card_le_card (spec_inc subset_union_right n))
    have g := Nat.pow_le_pow_left (show n≤9*a by unfold a;omega) 3
    have f := Nat.pow_le_pow_left (show n≤8*b by unfold b;omega) 2
    rw [Nat.mul_pow] at g f
    exact ⟨A,g.trans (Nat.mul_le_mul_left _ d),f.trans (Nat.mul_le_mul_left _ y)⟩
  intro h i j p c
  obtain ⟨A,l,_⟩ := h (729*j+72) (by omega)
  have a := repeat_bound p c A (729*j+72)
  have b := Nat.pow_le_pow_right (show 0<729*j+72 by omega) (show 1≤3 by decide)
  rw [pow_one] at b
  omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.every_length
