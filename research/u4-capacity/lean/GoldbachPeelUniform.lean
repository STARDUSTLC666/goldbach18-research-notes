import GoldbachPeelLocal

/-!
# A simultaneous inverse sieve for every row after one exceptional set
-/

namespace PeelUniform
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeCoverage FreeTarget FreeSieve FreeMain MaskCapacity EulerBounds
  ClassParameters PairedAsymptotic DivisorMoments
open MarkedUniform (levelZ)

def controlled (C : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ m ∈ mods N, tau m ≤ (log N)^22 → ∀ r ∈ range m, ∀ T ⊆ row m S r,
    rough (levelZ N) T →
    (m.totient:ℝ)*T.card ≤ coeff C * base N * E (charged N m T) + 10*SliceTail.err N

theorem uniform {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → (∀ n ∈ S, n ∉ PeelTail.exceptional C N A) →
        controlled C N S := by
  filter_upwards [PeelLocal.through hc,ProfileSquares.asymptotics] with N hw h
  intro D A hs ht S hS he m hm hτ r hr T hT hv
  have h₁ := (mem_Icc.mp hm).1
  have h₂ : 0 < (m:ℝ) := Nat.cast_pos.mpr h₁
  have hl := h.2.1
  have hp := zero_lt_one.trans_le hl
  have ha : 0 ≤ SliceTail.err N := by unfold SliceTail.err; positivity
  let e := 10*SliceTail.err N / m
  have hi : envelope C N m S (fun _ => e) := by
    refine ⟨fun _ => by unfold e; positivity,?_,?_⟩
    · rw [sum_const,nsmul_eq_mul,card_range]
      unfold e
      rw [mul_div_cancel₀ _ h₂.ne']
      unfold loss SliceTail.err
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (Nat.cast_nonneg _)) (by positivity)
    intro s _ f
    rcases eq_empty_or_nonempty (cell N m S s f) with he'|⟨d,hd⟩
    · rw [he',card_empty,Nat.cast_zero]
      exact add_nonneg (charge_nonneg hc hl m f) (by unfold e; positivity)
    obtain ⟨hd,hd',_⟩ := mem_filter.mp hd
    have hn : d < N := hS.elim (fun hu => (hs.1 d (hu hd)).2)
      (fun hu => (hs.2.1 d (hu hd)).2.1)
    rw [← hd']
    exact hw D A hs ht S hS d hn (he d hd) m hm hτ f
  have hi' := FreeInverse.single hc hl h₁ hr hi hT hv
  unfold e at hi'
  rwa [mul_div_cancel₀ _ h₂.ne'] at hi'

theorem mono {C : ℝ} {N : ℕ} {S T : Finset ℕ} (h : controlled C N S) (hi : T ⊆ S) :
    controlled C N T :=
  fun m hm hτ r hr V hv => h m hm hτ r hr V (hv.trans (filter_subset_filter _ hi))

end
end PeelUniform
