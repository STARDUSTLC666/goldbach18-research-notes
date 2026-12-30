import GoldbachNeighbors

/-!
# A uniform U4 estimate with two explicit uncovered terms
-/

namespace NeighborRows
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable
open scoped Classical
noncomputable section

theorem entries :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, P ⊆ rows N → (P.card:ℝ) ≤ scale N := by
  filter_upwards [ProfileSquares.asymptotics,power 3 1] with N hn hl
  intro P hp
  have hc : P.card ≤ level N := by simpa [rows,Nat.card_Icc] using card_le_card hp
  have h₁ : 1 ≤ (level N:ℝ) := by exact_mod_cast (positives hn.2.2.1).1
  have hh := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans
    ((le_self_pow₀ h₁ (by decide : (8:ℕ) ≠ 0)).trans (level_power hn.1))
  have hv := zero_lt_one.trans_le hn.2.1
  rw [one_mul] at hl
  unfold scale
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul hh hl (pow_nonneg hv.le _) (sqrt_nonneg _)).trans
    ((mul_self_sqrt (Nat.cast_nonneg _)).le.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hn.2.2.1)))

theorem priced {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ t K : ℝ, log N*t ≤ K*log (log N) →
      t*(coeff (C+259)*base N*(32*log N)) + 4*N/(log N)^4 ≤
        (32*coeff (C+259)*K+4)*scale N := by
  filter_upwards [ProfileSquares.asymptotics] with N hn
  intro t K hk
  have hl := hn.2.1
  have he' := hn.2.2.1
  have hp : 0 < log N := zero_lt_one.trans_le hl
  have h₂ := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (show 0 ≤ 32*coeff (C+259) from mul_nonneg (by norm_num)
      (coeff_pos (by positivity)).le) (base_nonneg hl))
  have h₃ : (N:ℝ)/(log N)^4 ≤ scale N := by
    unfold scale
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity : 0 < log N^3)
      (pow_le_pow_right₀ hl (by decide : 3 ≤ 4))).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he')) (by positivity))

  rw [add_mul,mul_div_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  rw [← base_scale]
  exact le_trans (le_of_eq (by ring)) (h₂.trans_eq (by ring))


theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ∀ (P : Finset ℕ) (R : ℕ → Finset ℕ), ok N P R →
          ∀ K : ℝ, L N * price P R ≤ K * ell N →
            (D.card:ℝ) ≤ (excess N P D A).card + loss N P R A +
              (B+32*coeff (C+259)*K+5)*scale N := by
  obtain ⟨B,hB,h⟩ := ExplicitCertificates.active_estimate hc
  refine ⟨B,hB,?_⟩
  filter_upwards [h,entries,priced hc,AveragedRow.progression (show 0 ≤ C+259 by positivity),
    total_error hc,ProfileSquares.asymptotics,scale_bound C] with N hb hen hpr hf ht hn hs'
  intro he D A hs htests P R hp K hk
  have hsub : P ⊆ rows N := by
    intro m hm
    exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hp m hm).1,(hp m hm).2.1⟩
  have hl := (positives hn.2.2.1).1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hl
  have hr : level N ≤ limit C N := Nat.le_floor
    ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans (wide_cut hc hn.2.1 (level_power hn.1) hs'))
  have hw (m : ℕ) (_ : m ∈ rows N) : mask P ones m ∈ Set.Icc (0:ℝ) 1 := by
    unfold mask ones
    split <;> simp
  have ha (a : ℕ) (h : a ∈ A) := (hs.2.1 a h).2.1
  have hv : strip C N A ⊆ A := fun _ h => (mem_core.mp h).1
  have hu := (FractionalCover.transfer hs hl hr hw).1
  have hrow (m : ℕ) (hm : m ∈ rows N) :
      (m.totient:ℝ)*ReflectedCounts.size N m (strip C N A) ≤
        coeff (C+259)*base N*(32*log N) := by
    have hh := hf he m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 A ha
    rw [balanced,show C+259+1=C+260 by ring] at hh
    exact hh
  linarith only [uncovered (D:=D) (A:=A) hsub,hu,ht D A hs htests,
    score_bound hv ha hp hsub hrow,hpr (price P R) K hk,
    hen P hsub,hb he D A hs htests]

end
end NeighborRows
