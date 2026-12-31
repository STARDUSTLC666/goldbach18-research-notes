import GoldbachMaskFull

/-!
# Discrepancy for survivors and for their two-prime cells
-/

namespace MaskCompare
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PeelRows MaskSplit ExplicitCertificates BranchTable BranchPacking FreeRich
open LocalTransfer (slice)

def close (N : ℕ) (D A : Finset ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ cutoff N ^ 8 → ∀ a : ℕ,
    |((slice m a D).card:ℝ) - (slice m a A).card| ≤ 11*SliceTail.err N/m

theorem moves {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ J : Marks, cost N J ≤ 5*log (log N) → close N (keep N D J) (keep N A J) := by
  filter_upwards [MaskTransfer.mask hc] with N h
  intro D A hs ht J hj m hm hx a
  have he (U : Finset ℕ) : cut U (AvoidScale.primes N) (table J) m a =
      slice m a (keep N U J) := by
    ext n
    simp only [cut,LocalTransfer.slice,keep,mem_filter]
    tauto
  have h₁ := h D A hs ht J hj m hm hx a
  rwa [MaskSplit.gap,he,he] at h₁

theorem total {N : ℕ} {S T : Finset ℕ} (hx : 1 ≤ cutoff N) (h : close N S T) :
    |(S.card:ℝ) - T.card| ≤ 11 * SliceTail.err N := by
  have he (U : Finset ℕ) : slice 1 0 U = U := by
    ext n
    simp [LocalTransfer.slice,Nat.ModEq,Nat.mod_one]
  have h₁ := h 1 le_rfl (one_le_pow₀ hx) 0
  rwa [he,he,Nat.cast_one,div_one] at h₁

theorem classes {p q n u x : ℕ} (hc : p.Coprime q) (hp : x ≡ n [MOD p])
    (hq : x ≡ u [MOD q]) (S : Finset ℕ) : cell S p n q u = slice (p*q) x S := by
  ext a
  have he : a ≡ x [MOD p*q] ↔ a ≡ n [MOD p] ∧ a ≡ u [MOD q] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact and_congr ⟨fun h => h.trans hp,fun h => h.trans hp.symm⟩
      ⟨fun h => h.trans hq,fun h => h.trans hq.symm⟩
  simp only [BranchPacking.cell,population,LocalTransfer.slice,mem_filter,he,and_assoc]

theorem short {N p q : ℕ} (hp : p ∈ primes N) (hq : q ∈ primes N) :
    p*q ≤ cutoff N ^ 8 := by
  have ha := (Nat.mem_primesLE.mp hp).1
  have hb := (Nat.mem_primesLE.mp hq).1
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ ((prime hp).pos.trans_le ha) (by decide)

theorem budget {N p q : ℕ} (hl : 44 ≤ log N) (hll : 1 ≤ log (log N))
    (hp : p.Prime) (hq : q.Prime) :
    4*(11*SliceTail.err N/(p*q:ℕ)) ≤ BranchPrune.quota N p q := by
  have h₁ : 1 ≤ log N := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  refine le_trans ?_ (SparseBalanced.quota_lower h₁ hll hp hq)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold SliceTail.err CommonErrors.rate
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

end
end MaskCompare
