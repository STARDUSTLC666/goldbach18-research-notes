import GoldbachTilePure

/-!
# At most 96 square table sizes of primes can spoil a quarter of the blocks
-/

namespace TileMarks
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileHazard TileParts TileSpread OrbitSquare TileCompare

def marks (Q : Finset ℕ) (T : Finset Table) (F G : Blocks) (p : ℕ) : ℝ :=
  ∑ b ∈ T, if p ∈ hits Q (F b ∪ G b) then 1 else 0

variable {Q D A : Finset ℕ} {T : Finset Table} {F G : Blocks} {p N m : ℕ}

theorem budget (hn : 2 ≤ N) (hq : pool N Q) (hf : Part N m A T F) (hg : Part N m D T G)
    (J : Finset ℕ) : ∑ p ∈ J, marks Q T F G p ≤ T.card * (24*(m:ℝ)^2) := by
  unfold marks
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  have hl : ∀ x ∈ F b ∪ G b, x < N := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (hf.simple _ hb _ hx).2.1
    exact (hg.simple _ hb _ hx).2.1
  have h := TileHazard.count hn hq hl
  have hs : (F b ∪ G b).card ≤ m+m := by
    simpa only [hf.size _ hb,hg.size _ hb] using card_union_le (F b) (G b)
  rw [sum_ite_mem J _ (fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]
  have hu := (card_le_card (inter_subset_right (s₁:=J) (s₂:=hits Q (F b ∪ G b)))).trans h
  exact_mod_cast (hu.trans ((Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hs 2)).trans_eq
    (by ring : 6 * (m+m)^2 = 24*m^2)))

theorem few (hn : 2 ≤ N) (hq : pool N Q) (hf : Part N m A T F) (hg : Part N m D T G) :
    ((Q.filter fun p => (T.card:ℝ) < 4*marks Q T F G p).card:ℝ) ≤ 96*(m:ℝ)^2 := by
  let J := Q.filter fun p => (T.card:ℝ) < 4*marks Q T F G p
  by_contra! hh
  have hJ : J.Nonempty := card_pos.mp (by exact_mod_cast
    (show (0:ℝ) < J.card from (by positivity : 0 ≤ 96*(m:ℝ)^2).trans_lt hh))
  have h := sum_lt_sum_of_nonempty hJ fun p hp => (mem_filter.mp hp).2
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  change 96*(m:ℝ)^2 < J.card at hh
  linarith only [mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α:=ℝ) T.card),
    budget hn hq hf hg J,h]

theorem mass [NeZero p] (hs : Shape N D A) (hf : Part N m A T F) (hg : Part N m D T G)
    (hp : p ∈ Q) (hpr : p.Prime) (hl : 3 ≤ p)
    (hc : 4 * marks Q T F G p ≤ (T.card:ℝ)) :
    (p:ℝ)*T.card*m ≤ total p T F G := by
  have h (b : Table) (hb : b ∈ T) :
      4*(p:ℝ)*m ≤ 3*unweighted p (G b) (F b) +
      4*(p:ℝ)*m*(if p ∈ hits Q (F b ∪ G b) then 1 else 0) := by
    split
    · rw [mul_one]
      exact le_add_of_nonneg_left (by unfold unweighted; positivity)
    · rename_i hn
      rw [mul_zero,add_zero]
      exact TilePure.lower hs hf hg hp hpr hl hb hn
  have ht := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at ht
  unfold marks at hc
  unfold total
  linarith only [ht,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (p:ℝ)*m)]

end
end TileMarks
