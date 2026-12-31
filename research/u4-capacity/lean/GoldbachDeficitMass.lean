import GoldbachProductRemaining

/-!
# Nonzero residue deficits in a row with a variable number of classes per prime
-/

namespace DeficitMass
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductProfile ProductWeights EulerBounds FactorLoss

def valid (B : Finset ℕ) (R : Table) : Prop :=
  ∀ p ∈ B, R p ⊆ range p ∧ 0 ∉ R p

def share (R : Table) (p : ℕ) := ((R p).card:ℝ) / ((p:ℝ)-1)
def total (B : Finset ℕ) (R : Table) := ∑ p ∈ B, share R p
def charge (B : Finset ℕ) (R : Table) := ∑ p ∈ B, share R p * log p

theorem range_share {p : ℕ} {R : Table} (hp : p.Prime) (hr : R p ⊆ range p ∧ 0 ∉ R p) :
    0 ≤ share R p ∧ share R p ≤ 1 := by
  have hx : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h : insert 0 (R p) ⊆ range p := insert_subset (mem_range.mpr hp.pos) hr.1
  have hc := card_le_card h
  rw [card_insert_of_notMem hr.2,card_range] at hc
  have he := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at he
  rw [share]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (by linarith), (div_le_one (by linarith : 0 < (p:ℝ)-1)).mpr
    (by linarith)⟩

theorem monotone {B J : Finset ℕ} {R : Table} (h : good B) (hr : valid B R) (hs : J ⊆ B) :
    charge J R ≤ charge B R :=
  sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
    mul_nonneg (range_share (h p hp) (hr p hp)).1 (log_natCast_nonneg _))

theorem ok {P B : Finset ℕ} {R : Table} (hp : good P) (h : valid B R) :
    ProductWeights.valid P (blocked B R) := by
  refine ⟨hp,fun p hP => insert_subset (mem_range.mpr (hp p hP).pos) ?_⟩
  split
  next he => exact (h _ he).1
  exact empty_subset _

theorem expense {P B : Finset ℕ} {R : Table} (hp : good P) (hi : B ⊆ P) (h : valid B R) :
    load P (blocked B R) ≤ W P + charge B R := by
  have he : P.filter (fun p => p ∈ B) = B := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hb => ⟨hi hb,hb⟩⟩
  have hx (p : ℕ) (hh : p ∈ P) :
      log p * freq (blocked B R) p ≤ log p / p + if p ∈ B then share R p * log p else 0 := by
    have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hp p hh).one_lt
    by_cases hb : p ∈ B
    · rw [freq,blocked,ite_eq_left hb,card_insert_of_notMem (h p hb).2,ite_eq_left hb,share]
      push_cast
      have he' := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (R p).card)
        (by linarith : (0:ℝ) < p-1) (by linarith : (p:ℝ)-1 ≤ p)
      linarith only [mul_le_mul_of_nonneg_right he' (log_natCast_nonneg p),
        show log p * (((R p).card:ℝ)+1)/p = log p/p + (R p).card/(p:ℝ)*log p by ring,
        show log p * ((((R p).card:ℝ)+1)/p) = log p * (((R p).card:ℝ)+1)/p by ring]
    simp [freq,blocked,hb,div_eq_mul_inv]
  have ht := sum_le_sum hx
  rw [sum_add_distrib,← sum_filter,he] at ht
  exact ht

end
end DeficitMass
