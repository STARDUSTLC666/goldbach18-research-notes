import GoldbachTilePairs

/-!
# An unequal pair of products can agree at fewer than four large primes
-/

namespace TileSpread
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TilePairs OrbitBand

def pool (N : ℕ) (Q : Finset ℕ) := ∀ p ∈ Q, band N (log (log N)) p
def collisions (p : ℕ) (X : Finset ℕ) : ℝ :=
  ∑ u ∈ X ×ˢ X, ∑ v ∈ X ×ˢ X, if mul u ≡ mul v [MOD p] then 1 else 0

variable {N m : ℕ} {Q X : Finset ℕ}

theorem sparse (hn : 1 ≤ N) (hq : pool N Q) (ht : 0 < m) (hm : m < N^2)
    (hd : ∀ p ∈ Q, p ∣ m) : Q.card < 4 := by
  have h : Q ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hq p hp).1,hd p hp,ht.ne'⟩
  have hu : ∏ p ∈ Q, p ≤ m := Nat.le_of_dvd ht
    ((prod_dvd_prod_of_subset Q m.primeFactors (fun p => p) h).trans (Nat.prod_primeFactors_dvd _))
  have hi : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  by_contra! hb
  have hle : (N:ℝ)^2 ≤ m := calc
    _ = sqrt N ^ 4 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ sqrt N ^ Q.card := pow_le_pow_right₀ hi hb
    _ = ∏ _p ∈ Q, sqrt N := (prod_const _).symm
    _ ≤ ∏ p ∈ Q, (p:ℝ) := prod_le_prod₀ (fun _ _ => sqrt_nonneg _)
      fun p hp => (hq p hp).2.1.le
    _ ≤ m := by rw [← Nat.cast_prod];exact Nat.cast_le.mpr hu
  exact hm.not_ge (by exact_mod_cast hle)

theorem congruences (hn : 1 ≤ N) (hq : pool N Q) {a b : ℕ} (ha : a < N^2) (hb : b < N^2) :
    (∑ p ∈ Q, if a ≡ b [MOD p] then (1:ℝ) else 0) ≤
      Q.card * (if a = b then (1:ℝ) else 0) + 3 := by
  rw [sum_boole]
  by_cases he : a = b
  · rw [ite_eq_left he,mul_one]
    exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_filter_le _ _)) (by norm_num)
  rw [ite_eq_right he,mul_zero,zero_add]
  have hs : pool N (Q.filter fun p => a ≡ b [MOD p]) :=
    fun p hp => hq p (mem_filter.mp hp).1
  have h : (Q.filter fun p => a ≡ b [MOD p]).card < 4 := by
    rcases lt_or_gt_of_ne he with h|h
    · exact sparse hn hs (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans_lt hb)
        (fun p hp => (Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp hp).2)
    exact sparse hn hs (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans_lt ha)
      (fun p hp => (Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp hp).2.symm)
  exact_mod_cast Nat.le_of_lt_succ h

theorem mean (hn : 1 ≤ N) (hq : pool N Q) (hx : light N X) :
    ∑ p ∈ Q, collisions p X ≤ 16 * Q.card * (X.card:ℝ)^2 + 3 * (X.card:ℝ)^4 := by
  unfold collisions
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ X ×ˢ X, ((Q.card:ℝ)*16 + X.card^2 * 3) := by
      apply sum_le_sum
      intro u hu
      rw [sum_comm]
      have h := sum_le_sum fun v hv => congruences hn hq (range_bound hx hu).2.1
        (range_bound hx (show v ∈ X ×ˢ X from hv)).2.1
      rw [sum_add_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,card_product,
        Nat.cast_mul,← sq] at h
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
        (by exact_mod_cast exact_count hx hu) (by positivity)) le_rfl)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul];ring

end
end TileSpread
