import GoldbachCertificates

/-!
# The loss in lifting a test from its conductor to modulus N
-/

namespace SignalLift
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

def losses (q : ℕ) (S : Finset ℕ) := S.filter fun a => ¬ a.Coprime q

theorem induction_cost {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) :
    ‖test χ S - test χ.primitiveCharacter S‖ ≤ ((losses q S).card:ℝ) := by
  unfold test losses
  rw [← sum_sub_distrib,card_filter,Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro a _
  by_cases h : a.Coprime q
  · have he : χ.primitiveCharacter (a : ZMod χ.conductor) = χ (a : ZMod q) := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime
        (a:=(a:ℤ)) (Nat.isCoprime_iff_coprime.mpr h)
    simp [he,h]
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime a q).mp h),
        ite_eq_left h,Nat.cast_one,zero_sub,norm_neg]
    exact χ.primitiveCharacter.norm_le_one _

theorem count {N q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ N) :
    (q.primeFactors.card:ℝ) ≤ 2 * log N := by
  have hp : 2 ^ q.primeFactors.card ≤ q := by
    have h := Finset.prod_le_prod (s:=q.primeFactors) (f:=fun _ => (2:ℕ)) (g:=id)
      (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)
    simpa using h.trans (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))
  have ht := Real.log_le_log (by positivity) ((show (2:ℝ) ^ q.primeFactors.card ≤ (q:ℝ)
    by exact_mod_cast hp).trans hq)
  rw [Real.log_pow] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) q.primeFactors.card)]

theorem bound {N q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ N) {A : Finset ℕ} {E : ℝ}
    (he : 0 ≤ E) (h : ∀ p : ℕ, p.Prime → ((A.filter (fun a => p ∣ a)).card:ℝ) ≤ E) :
    ((losses q A).card:ℝ) ≤ 2 * log N * E := by
  let F := fun p => A.filter (fun a => p ∣ a)
  have hs : losses q A ⊆ q.primeFactors.biUnion F := by
    intro a ha
    obtain ⟨hh,hc⟩ := mem_filter.mp ha
    obtain ⟨p,hp,hpa,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpq,NeZero.ne q⟩,
      mem_filter.mpr ⟨hh,hpa⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
    (le_trans ?_ (mul_le_mul_of_nonneg_right (count hq) he))
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => h p (Nat.prime_of_mem_primeFactors hp)

theorem deleted {N q : ℕ} [NeZero q] {D : Finset ℕ} (hq : (q:ℝ) ≤ N)
    (hd : ∀ d ∈ D, d.Prime) : ((losses q D).card:ℝ) ≤ 2 * log N := by
  have hu : losses q D ⊆ q.primeFactors := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have hp := hd p hm
    exact Nat.mem_primeFactors.mpr ⟨hp,of_not_not (mt hp.coprime_iff_not_dvd.mpr hn),NeZero.ne q⟩
  exact (Nat.cast_le.mpr (card_le_card hu)).trans (count hq)


theorem added {C : ℝ} {N : ℕ} [NeZero N] {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A) :
    ((losses N A).card:ℝ) ≤ 2 * log N * (tolerance C N + 1) := by
  have hh : √N ≤ tolerance C N :=
    le_mul_of_one_le_right (sqrt_nonneg _) (Real.one_le_rpow hl hc)
  apply bound le_rfl (by linarith [sqrt_nonneg N])
  intro p hp
  by_cases h : (p:ℝ) ≤ √N
  · exact prime_fiber hp h (fun d hd => (hs.1 d hd).1) hs.2.2.1 (pass ht)
  have hu : A.filter (fun a => p ∣ a) ⊆ (range (⌊√N⌋₊+1)).image (fun j => p*j) := by
    intro a ha
    obtain ⟨ha,⟨j,rfl⟩⟩ := mem_filter.mp ha
    refine mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),rfl⟩
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.pos : 0 < (p:ℝ))
    calc
      _ ≤ (N:ℝ) := by exact_mod_cast (hs.2.1 _ ha).2.1.le
      _ = √N * √N := (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sqrt_nonneg _)
  have hv := (card_le_card hu).trans card_image_le
  rw [card_range] at hv
  have hw := Nat.cast_le (α:=ℝ) |>.mpr hv
  push_cast at hw
  linarith only [hh,hw,Nat.floor_le (Real.sqrt_nonneg N)]

theorem small {C : ℝ} {N : ℕ} [NeZero N] {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A)
    (χ : DirichletCharacter ℂ N) (hχ : (χ.conductor:ℝ) ≤ √N) :
    ‖test χ D - test χ A‖ ≤ 7 * √N * (log N)^(⌈C⌉₊+1) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h₁ := (induction_cost χ A).trans (added hc hl hs ht)
  have h₂ := (induction_cost χ D).trans (deleted (N:=N) le_rfl fun d hd => (hs.1 d hd).1)
  have h₃ := ht χ.conductor χ.primitiveCharacter hχ
  have he := norm_sub_le_norm_sub_add_norm_sub (test χ A) (test χ.primitiveCharacter A) (test χ D)
  have hf := norm_sub_le_norm_sub_add_norm_sub (test χ.primitiveCharacter A) (test χ.primitiveCharacter D) (test χ D)
  rw [norm_sub_rev (test χ.primitiveCharacter D) (test χ D)] at hf
  have hw : 1 ≤ tolerance C N := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos N)) (Real.one_le_rpow hl hc)
  have hv : tolerance C N ≤ √N * (log N)^⌈C⌉₊ := by
    rw [tolerance,← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil C)) (sqrt_nonneg _)
  rw [norm_sub_rev,pow_succ]
  linarith only [he,hf,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hv (zero_le_one.trans hl),
    mul_le_mul_of_nonneg_left hw (zero_le_one.trans hl),
    le_mul_of_one_le_left (zero_le_one.trans hw) hl]

end
end SignalLift
