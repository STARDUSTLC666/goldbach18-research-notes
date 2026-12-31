import GoldbachPatternEntropy

/-!
# Empirical relative entropy of the entire joint law
-/

namespace PatternKL
open Filter Finset Real PatternTransfer PatternLaw PatternAtoms ClassCapacity CleanRows
  ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer PairedAsymptotic MaskCapacity PatternEvent PatternScore PatternEntropy
open scoped Classical
noncomputable section

def countAt (N q : ℕ) (W U : Finset ℕ) (v : Label) : ℝ :=
  (U.filter fun n => point N q W n = v).card

def density (N q : ℕ) (W U : Finset ℕ) (v : Label) :=
  countAt N q W U v / U.card / atom q W v

def divergence (N q : ℕ) (W U : Finset ℕ) :=
  (∑ n ∈ U, log (density N q W U (point N q W n))) / U.card

theorem grouped {N q : ℕ} {W U : Finset ℕ} (hq : 1 ≤ q) (w : Label → ℝ) :
    ∑ n ∈ U, w (point N q W n) =
      ∑ v ∈ space q W, countAt N q W U v * w v := by
  rw [← sum_fiberwise_of_maps_to (s:=U) (fun n _ => valid N hq W n)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun n hn => congrArg w (mem_filter.mp hn).2),sum_const,nsmul_eq_mul]
  rfl

theorem admits {N q : ℕ} {W U : Finset ℕ} (he : Even N) (hq : 1 ≤ q)
    (hw : legal N q W) (hne : U.Nonempty) :
    test q W (density N q W U) ∧ ∀ n ∈ U, 0 < density N q W U (point N q W n) := by
  have hc : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  refine ⟨⟨fun v hv => div_nonneg (div_nonneg (Nat.cast_nonneg _) hc.le)
    (atom_pos he hq hw hv).le,?_⟩,?_⟩
  · have h := grouped (N:=N) (W:=W) (U:=U) hq (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    calc
      _ = ∑ v ∈ space q W, countAt N q W U v / U.card := by
        refine sum_congr rfl fun v hv => ?_
        exact mul_div_cancel₀ _ (atom_pos he hq hw hv).ne'
      _ ≤ 1 := by rw [← sum_div,← h,div_self hc.ne']
  intro n hn
  apply div_pos _ (atom_pos he hq hw (valid N hq W n))
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨n,mem_filter.mpr ⟨hn,rfl⟩⟩)) hc

theorem optimal {N q : ℕ} {W U : Finset ℕ} {w : Label → ℝ} (he : Even N) (hq : 1 ≤ q)
    (hw : legal N q W) (hne : U.Nonempty) (ht : test q W w)
    (hp : ∀ n ∈ U, 0 < w (point N q W n)) :
    (∑ n ∈ U, log (w (point N q W n))) / U.card ≤ divergence N q W U := by
  have hc : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hd := (admits he hq hw hne).2
  let r := fun v => w v / density N q W U v
  have h₁ : ∑ n ∈ U, r (point N q W n) ≤ (U.card:ℝ) := by
    rw [grouped hq]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht.2 hc.le).trans_eq (mul_one _))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have h := atom_pos he hq hw hv
    by_cases hz : countAt N q W U v = 0
    · rw [hz,zero_mul]
      exact mul_nonneg hc.le (mul_nonneg h.le (ht.1 v hv))
    unfold r density
    exact le_of_eq (by field_simp)
  have h₂ (n : ℕ) (hn : n ∈ U) : log (w (point N q W n)) -
      log (density N q W U (point N q W n)) ≤ r (point N q W n) - 1 := by
    rw [← log_div (hp n hn).ne' (hd n hn).ne']
    exact log_le_sub_one_of_pos (div_pos (hp n hn) (hd n hn))
  have h₃ := sum_le_sum h₂
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h₃
  exact div_le_div_of_nonneg_right (by linarith only [h₁,h₃]) hc.le

theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, U.Nonempty → scale N ≤ U.card →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    (U.card:ℝ) * exp (divergence N q W U) ≤ 128 * coeff C * exp 1 * volume N := by
  filter_upwards [PatternEntropy.large hc] with N h
  intro he D A hs ht U hu hne hbig q hq hQ W hw
  obtain ⟨h₁,h₂⟩ := admits he hq hw hne
  exact h he D A hs ht U hu hne hbig q hq hQ W hw _ h₁ h₂

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    log (log N) - log (log (log N)) ≤ divergence N q W U → (U.card:ℝ) ≤ K * scale N := by
  let M := 128 * coeff C * exp 1
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [bound hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht U hu q hq hQ W hw hd
  have hF := MarkedUniform.scale_nonneg N
  have h₀ := le_mul_of_one_le_left hF (le_max_left (1:ℝ) M)
  rcases le_or_gt (U.card:ℝ) (scale N) with hx|hx
  · exact hx.trans h₀
  have hne := card_pos.mp (Nat.cast_pos.mp (hF.trans_lt hx))
  have h₁ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd)
    (Nat.cast_nonneg (α:=ℝ) U.card)).trans (h he D A hs ht U hu hne hx.le q hq hQ W hw)
  have hp := zero_lt_one.trans_le hn.2.1
  have hr := zero_lt_one.trans_le hn.2.2.1
  rw [Real.exp_sub,Real.exp_log hp,Real.exp_log hr,volume] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)
  rw [← base_scale]
  field_simp at h₁
  unfold M
  linarith only [h₁]

end
end PatternKL
