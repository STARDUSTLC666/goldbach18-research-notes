import GoldbachChoiceRemaining

/-!
# The squared discrepancy of all reduced residue classes in a swap
-/

namespace CharacterEnergy
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

def gapAt (q : ℕ) (D A : Finset ℕ) (r : ℕ) : ℝ :=
  (fiber q r D).card - ((fiber q r A).card : ℝ)

def reduced (q : ℕ) := (range q).filter fun r => r.Coprime q

def diff {q : ℕ} (D A : Finset ℕ) (χ : DirichletCharacter ℂ q) := test χ D - test χ A

theorem collect {q : ℕ} (hq : 0 < q) (S : Finset ℕ) (χ : DirichletCharacter ℂ q) :
    test χ S = ∑ r ∈ reduced q, ((fiber q r S).card : ℂ) * χ (r : ZMod q) := by
  have hm : ∀ n ∈ S, n % q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n hq)
  unfold test reduced
  rw [← sum_fiberwise_of_maps_to (g:=fun n => n % q) hm, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have h : (∑ n ∈ S with n % q = r, χ (n : ZMod q)) =
      ((fiber q r S).card : ℂ) * χ (r : ZMod q) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun n hn => ?_
    have he : n % q = r := (mem_filter.mp hn).2
    rw [← he,ZMod.natCast_mod]
  rw [h]
  split
  · rfl
  · rename_i hr
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime r q).mp hr),mul_zero]

theorem expand {q : ℕ} (hq : 0 < q) (D A : Finset ℕ) (χ : DirichletCharacter ℂ q) :
    diff D A χ = ∑ r ∈ reduced q, (gapAt q D A r : ℂ) * χ (r : ZMod q) := by
  rw [diff,collect hq,collect hq,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← sub_mul,gapAt]
  push_cast
  rfl

theorem inverse {q r : ℕ} (hc : r.Coprime q) (χ : DirichletCharacter ℂ q) :
    χ⁻¹ (r : ZMod q) = χ (r : ZMod q)⁻¹ := by
  have h : χ (r : ZMod q) * χ (r : ZMod q)⁻¹ = 1 := by
    rw [← map_mul,ZMod.coe_mul_inv_eq_one _ hc,map_one]
  rw [MulChar.inv_apply_eq_inv']
  exact inv_eq_of_mul_eq_one_right h

theorem identity {q : ℕ} [NeZero q] (D A : Finset ℕ) :
    ∑ χ : DirichletCharacter ℂ q, diff D A χ⁻¹ * diff D A χ =
      (q.totient:ℂ) * ((∑ r ∈ reduced q, (gapAt q D A r)^2 : ℝ) : ℂ) := by
  have h (χ : DirichletCharacter ℂ q) :
      diff D A χ⁻¹ * diff D A χ = ∑ r ∈ reduced q,
        (gapAt q D A r : ℂ) * (χ⁻¹ (r : ZMod q) * diff D A χ) := by
    rw [expand (NeZero.pos q) D A χ⁻¹,sum_mul]
    simp only [mul_assoc]
  simp_rw [h]
  rw [sum_comm,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hr',hc⟩ := mem_filter.mp hr
  have hlt := mem_range.mp hr'
  rw [← mul_sum]
  simp_rw [inverse hc,diff,mul_sub]
  rw [sum_sub_distrib,orthogonal hlt hc,orthogonal hlt hc,gapAt]
  push_cast
  ring

theorem units {q : ℕ} [NeZero q] {D A : Finset ℕ} {B : ℝ}
    (ht : ∀ χ : DirichletCharacter ℂ q, ‖test χ A - test χ D‖ ≤ B) :
    ∑ r ∈ reduced q, (gapAt q D A r)^2 ≤ B^2 := by
  have hb (χ : DirichletCharacter ℂ q) : ‖diff D A χ‖ ≤ B := by
    rw [diff,norm_sub_rev]
    exact ht χ
  have h (χ : DirichletCharacter ℂ q) :
      ‖diff D A χ⁻¹ * diff D A χ‖ ≤ B^2 := by
    rw [norm_mul,sq]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb χ))
  have ha := (norm_sum_le univ (fun χ : DirichletCharacter ℂ q =>
    diff D A χ⁻¹ * diff D A χ)).trans (sum_le_sum (s:=univ) (fun χ _ => h χ))
  have he : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [identity,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _),sum_const,card_univ,he,nsmul_eq_mul] at ha
  exact le_of_mul_le_mul_left ha (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))

end
end CharacterEnergy
