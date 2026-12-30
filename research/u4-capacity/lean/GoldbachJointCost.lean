import GoldbachCrossCover

/-!
# Joint cost gives an unconditional two-sided criterion for U4
-/

namespace CrossCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels
open scoped Classical
noncomputable section

theorem portion {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ P Q : Finset ℕ, P ⊆ rows N → fits N P Q →
        ∀ u v : ℕ → ℝ, (∀ m ∈ P, u m ∈ Set.Icc (0:ℝ) 1) → (∀ r ∈ Q, 0 ≤ v r) →
          covers N Q v A → ∀ K : ℝ, log N * joint P Q u v ≤ K * log (log N) →
          mass N (mask P u) D ≤ (32*coeff (C+259)*K+4)*scale N := by
  filter_upwards [CrossCover.estimate hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht P Q hp hf u v hu hv ha K hk
  have h₁ := h he D A hs ht P Q hp hf u v hu hv ha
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
  refine h₁.trans ?_
  unfold L
  rw [add_mul,mul_div_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  rw [← base_scale]
  exact le_trans (le_of_eq (by ring)) (h₂.trans_eq (by ring))


theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ P Q : Finset ℕ, P ⊆ rows N → fits N P Q →
        ∀ u v : ℕ → ℝ, (∀ m ∈ P, u m ∈ Set.Icc (0:ℝ) 1) → (∀ r ∈ Q, 0 ≤ v r) →
          covers N P u D → covers N Q v A → ∀ K : ℝ, log N * joint P Q u v ≤ K * log (log N) →
          (D.card:ℝ) ≤ (32*coeff (C+259)*K+4)*scale N := by
  filter_upwards [CrossCover.portion hc] with N h
  intro he D A hs ht P Q hp hf u v hu hv hd ha K hk
  have hh := h he D A hs ht P Q hp hf u v hu hv ha K hk
  rwa [complete (CrossCover.full hp hd)] at hh

theorem coprime {P Q : Finset ℕ} (h : ∀ m ∈ P, ∀ r ∈ Q, m.Coprime r)
    (u v : ℕ → ℝ) :
    joint P Q u v = (∑ m ∈ P, u m/(m.totient:ℝ))*(∑ r ∈ Q, v r/(r.totient:ℝ)) := by
  rw [joint,sum_mul_sum]
  refine sum_congr rfl fun m hm => sum_congr rfl fun r hr => ?_
  have hh := h m hm r hr
  rw [hh.lcm_eq_mul,Nat.totient_mul hh,Nat.cast_mul,div_mul_div_comm]

def ones (_ : ℕ) : ℝ := 1

theorem covered {N : ℕ} {P S : Finset ℕ} (h : TagCover.covers N P S) :
    covers N P ones S := by
  intro n hn
  obtain ⟨p,hp,hd⟩ := h n hn
  exact (show 1 ≤ if p ∣ N-n then ones p else 0 by simp [hd,ones]).trans
    (single_le_sum (f:=fun m => if m ∣ N-n then ones m else 0)
      (fun m _ => by unfold ones; split <;> norm_num) hp)

end
end CrossCover
