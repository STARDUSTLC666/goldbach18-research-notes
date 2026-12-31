import GoldbachSparseFamily

/-!
# One common domain of disjoint matchings at two modulus ranges
-/

namespace SparseRounds
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence SparseFamily PairedAsymptotic

def short (N : ℕ) := mods N ×ˢ Icc 1 (level N ^ 3)
def long (N : ℕ) := Icc 1 (level N ^ 4) ×ˢ ({0} : Finset ℕ)
def rounds (N : ℕ) := short N ∪ long N
def number (N : ℕ) := 2 * level N ^ 5

theorem counts (N : ℕ) : (short N).card = level N ^ 5 ∧ (long N).card = level N ^ 4 := by
  simp only [short,long,mods,card_product,Nat.card_Icc,Nat.add_sub_cancel,
    card_singleton,mul_one]
  exact ⟨(pow_add _ 2 3).symm,trivial⟩

theorem length {N : ℕ} (hx : 1 ≤ level N) : (rounds N).card ≤ number N := by
  refine (card_union_le _ _).trans ?_
  rw [(counts N).1,(counts N).2,number,two_mul]
  exact Nat.add_le_add le_rfl (pow_le_pow_right₀ hx (by decide))

theorem valid_round {N : ℕ} (hn : 1 ≤ N) (hx : 1 ≤ level N) :
    ∀ j ∈ rounds N, 0 < j.1 ∧ (j.1:ℝ) ≤ sqrt N := by
  intro j hj
  have hu : j.1 ∈ Icc 1 (level N ^ 4) := by
    rcases mem_union.mp hj with h|h
    · obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp h).1
      exact mem_Icc.mpr ⟨h₁,h₂.trans (pow_le_pow_right₀ hx (by decide))⟩
    exact (mem_product.mp h).1
  have hx' : (1:ℝ) ≤ level N := by exact_mod_cast hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
  have h₃ : (j.1:ℝ) ≤ (level N:ℝ)^4 := by exact_mod_cast h₂
  exact ⟨h₁,h₃.trans ((pow_le_pow_right₀ hx' (by decide : 4 ≤ 8)).trans (level_power hn))⟩

theorem costs {C : ℝ} {N : ℕ} (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hx : 1 ≤ level N) :
    ∑ i ∈ rounds N, fee C N (number N) i ≤
      12 * (level N:ℝ)^6 * (tolerance C N + 1) := by
  let X := (level N:ℝ)
  let B := tolerance C N
  have hx' : 1 ≤ X := by unfold X; exact_mod_cast hx
  have hb : sqrt N ≤ B := le_mul_of_one_le_right (sqrt_nonneg _) (one_le_rpow hl hc)
  have hp := (sqrt_nonneg _).trans hb
  have hx₈ : X^8 ≤ B := (level_power hn).trans hb
  have hK : (number N:ℝ) = 2*X^5 := by simp [number,X]
  have h₁ (i : Round) (hi : i ∈ short N) :
      fee C N (number N) i ≤ 4*X*B+X^2*(2*X^5) := by
    have h : (i.1:ℝ) ≤ X^2 := by
      unfold X
      exact_mod_cast (mem_Icc.mp (mem_product.mp hi).1).2
    have h' : sqrt i.1 ≤ X := sqrt_le_iff.mpr ⟨zero_le_one.trans hx',h⟩
    rw [fee,hK]
    change 4*sqrt i.1*B + _ ≤ _
    gcongr
  have h₂ (i : Round) (hi : i ∈ long N) :
      fee C N (number N) i ≤ 4*X^2*B+X^4*(2*X^5) := by
    have h : (i.1:ℝ) ≤ X^4 := by
      unfold X
      exact_mod_cast (mem_Icc.mp (mem_product.mp hi).1).2
    have h' : sqrt i.1 ≤ X^2 := sqrt_le_iff.mpr ⟨by positivity,by rw [← pow_mul]; exact h⟩
    rw [fee,hK]
    change 4*sqrt i.1*B + _ ≤ _
    gcongr
  have hd : Disjoint (short N) (long N) := by
    apply disjoint_left.mpr
    intro i hi hj
    have ht := (mem_Icc.mp (mem_product.mp hi).2).1
    have hh := mem_singleton.mp (mem_product.mp hj).2
    omega
  rw [rounds,sum_union hd]
  refine (add_le_add (sum_le_sum h₁) (sum_le_sum h₂)).trans ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,(counts N).1,(counts N).2,
    Nat.cast_pow,Nat.cast_pow]
  have ha : X^12 ≤ X^6*B := by
    rw [show (12:ℕ) = 6+6 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx' (by decide : 6 ≤ 8)).trans hx₈)
      (by positivity)
  have hb' : X^13 ≤ X^6*B := by
    rw [show (13:ℕ) = 6+7 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx' (by decide : 7 ≤ 8)).trans hx₈)
      (by positivity)
  change X^5 * _ + X^4 * _ ≤ 12 * X^6 * (B+1)
  linarith only [ha,hb',show 0 ≤ X^6 by positivity]

theorem simultaneous {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ 24*SliceTail.err N ∧
        ∃ f, packed (rounds N) V A f := by
  filter_upwards [ProfileSquares.asymptotics,SliceTail.overhead hc] with N h hh
  intro D A hs ht
  have hx := (positives h.2.2.1).1
  obtain ⟨V,hV,h₁,h₂⟩ := common hc h.2.1 hs ht _ (length hx) (valid_round h.1 hx)
  refine ⟨V,hV,h₁.trans ((costs hc h.1 h.2.1 hx).trans ?_),h₂⟩
  linarith only [hh]

end
end SparseRounds
