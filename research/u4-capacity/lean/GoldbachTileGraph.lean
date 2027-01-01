import GoldbachWaveRemaining

/-!
# A finite bipartite graph supplies many columns of high degree
-/

namespace TileGraph
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section


def left (E : Finset (ℕ × ℕ)) (V : Finset ℕ) (y : ℕ) :=
  V.filter fun x => (x,y) ∈ E

def right (E : Finset (ℕ × ℕ)) (Y : Finset ℕ) (x : ℕ) :=
  Y.filter fun y => (x,y) ∈ E

theorem mass (E : Finset (ℕ × ℕ)) (V Y : Finset ℕ) :
    ∑ y ∈ Y, ((left E V y).card:ℝ) = ((V ×ˢ Y ∩ E).card:ℝ) := by
  have h : (V ×ˢ Y) ∩ E = (V ×ˢ Y).filter (· ∈ E) := by ext; simp
  rw [h,card_filter,sum_product_right]
  simp only [left,card_filter,Nat.cast_sum]

theorem transpose (E : Finset (ℕ × ℕ)) (V Y : Finset ℕ) :
    ∑ x ∈ V, ((right E Y x).card:ℝ) = ∑ y ∈ Y, ((left E V y).card:ℝ) := by
  simp only [right,left,card_filter,Nat.cast_sum]
  rw [sum_comm]

def high (E : Finset (ℕ × ℕ)) (V : Finset ℕ) (d : ℝ) :=
  V.filter fun y => 2*d ≤ ((left E V y).card:ℝ)

theorem many {E : Finset (ℕ × ℕ)} {V : Finset ℕ} {Z d : ℝ}
    (hd : 0 < d) (hv : (V.card:ℝ) ≤ Z) (he : E ⊆ V ×ˢ V)
    (h : 3*Z*d < (E.card:ℝ)) : d ≤ ((high E V d).card:ℝ) := by
  have hz : 0 ≤ Z := (Nat.cast_nonneg _).trans hv
  have ht : (E.card:ℝ) ≤ (V.card:ℝ)*(2*d) + ((high E V d).card:ℝ)*Z := by
    have hm := mass E V V
    rw [inter_eq_right.mpr he] at hm
    rw [← hm]
    calc
      _ ≤ ∑ y ∈ V, (2*d + if 2*d ≤ ((left E V y).card:ℝ) then Z else 0) := by
        refine sum_le_sum fun y _ => ?_
        have hu : ((left E V y).card:ℝ) ≤ Z :=
          (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hv
        split <;> linarith
      _ = _ := by rw [sum_add_distrib,← sum_filter];simp [high]
  by_contra! hbad
  have hb := mul_le_mul_of_nonneg_right hbad.le hz
  have ha := mul_le_mul_of_nonneg_right hv hd.le
  linarith

theorem free {E : Finset (ℕ × ℕ)} {X V : Finset ℕ} {y : ℕ} {d : ℝ}
    (hy : y ∈ high E V d) (hx : (X.card:ℝ) ≤ d) :
    d ≤ ((left E (V \ X) y).card:ℝ) := by
  have he : left E (V \ X) y = left E V y \ X := by ext; simp [left];tauto
  rw [he]
  have h := (mem_filter.mp hy).2
  have hg := card_sdiff_add_card_inter (left E V y) X
  have hu : ((left E V y).card:ℝ) ≤ ((left E V y \ X).card:ℝ) + X.card := by
    exact_mod_cast (le_of_eq hg.symm).trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  linarith

end
end TileGraph
