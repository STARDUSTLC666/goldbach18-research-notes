import GoldbachFanBudget

/-!
# Converting degrees to cross-table row and column multiplicities
-/

namespace FanIncidence
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanBudget FanLoad FanPrune FanMeter TileBlock TilePartition TileSize

def repeats (T : Finset Table) (i : Table → Finset ℕ) (p : ℕ) :=
  (T.filter fun b => p ∈ i b).card

variable {r : ℕ} {s : ℝ} {T : Finset Table} {A : Finset ℕ} {g : ℕ → ℕ}

theorem column {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p ≤ q) :
    other (p*q) = q := by
  rw [other,least hp hq he]
  exact (Nat.eq_div_of_mul_eq_right hp.ne_zero rfl).symm

theorem rows (ht : Tiling r s g A T) (p : ℕ) :
    degree Nat.minFac (cover T) p = (repeats T Prod.fst p:ℝ) * ⌈s⌉₊ := by
  unfold degree cover repeats
  rw [card_filter, sum_biUnion ht.1,card_filter]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have h := (ht.2 b hb).1
  have he (e : ℕ × ℕ) (hx : e ∈ b.1 ×ˢ b.2) : (mul e).minFac = e.1 := by
    obtain ⟨h₁,h₂,h₃⟩ := h.2.2.1 _ hx
    exact least h₁ h₂ h₃
  rw [cells,sum_image h.inj]
  rw [sum_congr rfl (fun e hx => by rw [he e hx] :
    ∀ e ∈ b.1 ×ˢ b.2, (if (mul e).minFac = p then (1:ℝ) else 0) =
      (if e.1 = p then 1 else 0)),sum_product_right]
  simp [h.2.1,ite_mul]

theorem cols (ht : Tiling r s g A T) (p : ℕ) :
    degree other (cover T) p = (repeats T Prod.snd p:ℝ) * r := by
  unfold degree cover repeats
  rw [card_filter,sum_biUnion ht.1,card_filter]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have h := (ht.2 b hb).1
  have he (e : ℕ × ℕ) (hx : e ∈ b.1 ×ˢ b.2) : other (mul e) = e.2 := by
    obtain ⟨h₁,h₂,h₃⟩ := h.2.2.1 _ hx
    exact column h₁ h₂ h₃
  rw [cells,sum_image h.inj]
  rw [sum_congr rfl (fun e hx => by rw [he e hx] :
    ∀ e ∈ b.1 ×ˢ b.2, (if other (mul e) = p then (1:ℝ) else 0) =
      (if e.2 = p then 1 else 0)),sum_product]
  simp [h.1,ite_mul]

end
end FanIncidence
