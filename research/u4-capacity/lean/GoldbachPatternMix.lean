import GoldbachPatternPredict

/-!
# Fractional coverage by probes at different moduli

The number of probes is unrestricted. Each pays its reference mean in the
main term and its maximum in the exceptional term. The value on a nonunit
residue is allowed to differ from the value at the projected observation.
-/

namespace PatternMix
open Filter Finset Real PatternTransfer PatternLaw PatternAtoms ClassCapacity CleanRows
  ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer PairedAsymptotic MaskCapacity PatternEvent PatternScore
open scoped Classical
noncomputable section

structure Probe (N : ℕ) where
  q : ℕ
  W : Finset ℕ
  hq : 1 ≤ q
  hQ : q ≤ level N
  hw : legal N q W
  weight : Label → ℝ
  cap : ℝ
  lower : ∀ v, 0 ≤ weight v
  upper : ∀ v, weight v ≤ cap

def mean {N : ℕ} (t : Probe N) := ∑ v ∈ space t.q t.W, atom t.q t.W v * t.weight v
def value {N : ℕ} (t : Probe N) (n : ℕ) := t.weight (sample N t.q t.W n)

theorem single {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, ∀ t : Probe N, ∑ n ∈ U, value t n ≤
      budget C N * mean t + 534 * unitError N * t.cap := by
  filter_upwards [PatternTransfer.uniform hc] with N h
  intro he D A hs ht U hu t
  obtain ⟨R,_,hl,hr⟩ := h he D A hs ht t.q t.hq t.hQ
  have hx : ∑ n ∈ R, value t n ≤ budget C N * mean t := by
    rw [← sum_fiberwise_of_maps_to (hr t.W t.hw).1,mean,mul_sum]
    refine sum_le_sum fun v hv => ?_
    unfold value
    rw [sum_congr rfl (fun n hn => congrArg t.weight (mem_filter.mp hn).2),
      sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hr t.W t.hw).2 v hv) (t.lower v)
  rw [← sum_inter_add_sum_sdiff U R]
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun n _ _ => t.lower (sample N t.q t.W n))).trans hx) ?_
  have hl' := (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff_left R hu))).trans hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl' ((t.lower (0,∅)).trans (t.upper _)))
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun n _ => t.upper (sample N t.q t.W n)

def covered (N : ℕ) (U : Finset ℕ) : Prop :=
  ∃ (I : Finset ℕ) (t : ℕ → Probe N),
    log N * ∑ i ∈ I, mean (t i) ≤ log (log N) ∧
    (∑ i ∈ I, (t i).cap) ≤ (log N)^2 * (log (log N))^2 ∧
    ∀ n ∈ U, 1 ≤ ∑ i ∈ I, value (t i) n

theorem allowance {N : ℕ} (hl : 1 ≤ log N) :
    unitError N * ((log N)^2 * (log (log N))^2) = scale N := by
  unfold unitError scale
  field_simp

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, covered N U → (U.card:ℝ) ≤ (128 * coeff C + 534) * scale N := by
  filter_upwards [single hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht U hu hf
  obtain ⟨I,t,hμ,hc',hU⟩ := hf
  have h₁ := sum_le_sum hU
  rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at h₁
  have h₂ := h₁.trans (sum_le_sum fun i (_ : i ∈ I) => h he D A hs ht U hu (t i))
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_assoc] at h₂
  rw [add_mul]
  refine h₂.trans (add_le_add ?_ ?_)
  · have hx := small_mass hc hn.2.1 (K:=1) (hμ.trans_eq (one_mul _).symm)
    simpa only [mul_one] using hx
  have hp : 0 ≤ unitError N := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (log_natCast_nonneg N) _)
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc' hp).trans_eq (allowance hn.2.1))
    (by norm_num)

end
end PatternMix
