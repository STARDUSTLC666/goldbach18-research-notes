import GoldbachRowSieve

/-!
# Inverse bounds on every rough subset, with a budget shared across moduli
-/

namespace RowUniform
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeCoverage FreeTarget FreeSieve FreeMain MaskCapacity EulerBounds
  ClassParameters PairedAsymptotic
open MarkedUniform (levelZ)

def control (C : ℝ) (N : ℕ) (S : Finset ℕ) (e : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ e m) ∧ (∑ m ∈ mods N, e m) ≤ 10*SliceTail.err N ∧
  ∀ m ∈ mods N, ∀ r ∈ range m, ∀ T ⊆ row m S r, rough (levelZ N) T →
    (m.totient:ℝ)*T.card ≤ coeff C * base N * E (charged N m T) + m*e m

theorem all_rows {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∃ e, control C N S e := by
  filter_upwards [RowSieve.simultaneous hc,FreeSieve.simultaneous hc,
    ProfileSquares.asymptotics] with N hw hu h
  intro D A hs ht S hS
  obtain ⟨e,he⟩ := hw D A hs ht S hS
  refine ⟨e,he.1,he.2.1,?_⟩
  intro m hm r hr T hT hv
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  have hx := (positives h.2.2.1).1
  obtain ⟨b,hb⟩ := hu m hm₁ (hm₂.trans (pow_le_pow_right₀ hx (by decide))) D A hs ht S hS
  have hi : envelope C N m S (fun s => min (b s) (e m)) := by
    refine ⟨fun s => le_min (hb.1 s) (he.1 m),
      (sum_le_sum (fun s _ => min_le_left (b s) (e m))).trans hb.2.1,?_⟩
    intro s hs' f
    rcases le_total (b s) (e m) with h'|h'
    · simp only [min_eq_left h']
      exact hb.2.2 s hs' f
    · simp only [min_eq_right h']
      exact he.2.2 m hm s hs' f
  exact (FreeInverse.single hc h.2.1 hm₁ hr hi hT hv).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)))

def cost (N : ℕ) (I : Finset ℕ) (T : ℕ → Finset ℕ) :=
  ∑ m ∈ I, E (charged N m (T m)) / m.totient

def in_rows (N : ℕ) (I S : Finset ℕ) (T : ℕ → Finset ℕ) : Prop :=
  ∀ m ∈ I, (∃ r ∈ range m, T m ⊆ row m S r) ∧ rough (levelZ N) (T m)

theorem cumulative {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∀ I ⊆ mods N, ∀ T : ℕ → Finset ℕ,
    in_rows N I S T →
    (∑ m ∈ I, ((T m).card:ℝ)) ≤
      coeff C * base N * cost N I T + 400 * log (log N) * SliceTail.err N := by
  filter_upwards [all_rows hc,FreeThreshold.totient_uniform,ProfileSquares.asymptotics]
    with N h hφ hn
  intro D A hs ht S hS I hi T hT
  obtain ⟨e,he⟩ := h D A hs ht S hS
  have hp := zero_lt_one.trans_le hn.2.2.1
  have each (m : ℕ) (hm : m ∈ I) :
      ((T m).card:ℝ) ≤ coeff C * base N * (E (charged N m (T m)) / m.totient) +
        40 * log (log N) * e m := by
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp (hi hm)
    obtain ⟨⟨r,hr,hu⟩,hv⟩ := hT m hm
    have h₁ := he.2.2 m (hi hm) r hr (T m) hu hv
    have h₂ := mul_le_mul_of_nonneg_right
      (hφ m hm₁ (hm₂.trans (range_bound hn.1).1)) (he.1 m)
    have ht' : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm₁
    apply le_of_mul_le_mul_left _ ht'
    refine h₁.trans ((add_le_add le_rfl h₂).trans_eq ?_)
    field_simp
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have he' := (sum_le_sum_of_subset_of_nonneg hi (fun m _ _ => he.1 m)).trans he.2.1
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq (by ring))

theorem overhead {N : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    400 * log (log N) * SliceTail.err N ≤ 400 * scale N := by
  have := zero_lt_one.trans_le hl
  have := zero_lt_one.trans_le hll
  have hh := one_le_mul_of_one_le_of_one_le hll hl
  unfold SliceTail.err scale
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)]

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∀ I ⊆ mods N, ∀ T : ℕ → Finset ℕ,
    in_rows N I S T → ∀ J : ℝ, cost N I T ≤ J * log (log N) →
    (∑ m ∈ I, ((T m).card:ℝ)) ≤ (coeff C * J + 400) * scale N := by
  filter_upwards [cumulative hc,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht S hS I hi T hT J hj
  refine (h D A hs ht S hS I hi T hT).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hj
    (mul_nonneg (coeff_pos hc).le (base_nonneg hn.2.1))) (overhead hn.2.1 hn.2.2.1)).trans_eq ?_
  rw [← base_scale]
  ring

end
end RowUniform
