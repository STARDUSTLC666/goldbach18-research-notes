import GoldbachPatternScore

/-!
# A variational estimate without discarding exceptional observations

The test is any nonnegative function of the full label of reference
expectation at most one. Only its values on the given subset must be positive.
-/

namespace PatternEntropy
open Filter Finset Real PatternTransfer PatternLaw PatternAtoms ClassCapacity CleanRows
  ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer PairedAsymptotic MaskCapacity PatternEvent PatternScore
open scoped Classical
noncomputable section

theorem sizes {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 3204 ≤ log N ∧ 1 ≤ budget C N ∧
      3204 * unitError N * log N ≤ scale N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileSquares.asymptotics,ClassParameters.range_bound hc,
    ClassParameters.levels,hg.eventually (eventually_ge_atTop 3204)] with N hn hr ht hl
  change 3204 ≤ log N at hl
  have h := hn.2.1
  have h' := hn.2.2.1
  have h₁ : log N ^ 5 ≤ (N:ℝ) := (ht.2.2.1.trans hr.2.1).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast hn.1) (by decide)⟩)
  have hb : 1 ≤ base N := by
    rw [base,le_div_iff₀ (by positivity),one_mul]
    exact ((pow_le_pow_right₀ h (by decide : 3 ≤ 5)).trans h₁).trans
      (le_mul_of_one_le_right (by positivity) h')
  have hc' : 1 ≤ coeff C := by unfold coeff; linarith only [hc]
  refine ⟨hl,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 128) hc')
    (one_le_mul_of_one_le_of_one_le hb h),?_⟩
  calc
    _ ≤ log N * unitError N * log N := by
      unfold unitError
      gcongr
    _ = (N:ℝ) / (log N)^3 := by
      unfold unitError
      field_simp
    _ ≤ scale N := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ h')) (by positivity)

theorem individual {q N : ℕ} {W : Finset ℕ} {w : Label → ℝ} {v : Label}
    (ht : test q W w) (hv : v ∈ space q W)
    (hm : 1 ≤ 64 * (N:ℝ)^3 * atom q W v)
    (ha : ∀ u ∈ space q W, 0 < atom q W u) :
    w v ≤ 64 * (N:ℝ)^3 := by
  have h₀ : atom q W v * w v ≤ 1 :=
    (single_le_sum (f:=fun u => atom q W u * w u)
      (fun u hu => mul_nonneg (ha u hu).le (ht.1 u hu)) hv).trans ht.2
  exact le_of_mul_le_mul_left (h₀.trans (hm.trans_eq (mul_comm _ _))) (ha v hv)

theorem log_total {U R : Finset ℕ} {f : ℕ → ℝ} {B : ℝ} {N : ℕ}
    (hl : 3204 ≤ log N) (hn : 1 ≤ N) (hu : (U.card:ℝ) ≤ N) (hne : U.Nonempty)
    (hb : 1 ≤ B) (havg : ∑ n ∈ R, f n ≤ B)
    (hr : ∀ n ∈ R, 0 ≤ f n) (hf : ∀ n ∈ U, 0 < f n ∧ f n ≤ 64 * (N:ℝ)^3) :
    ∑ n ∈ U, log (f n) ≤ U.card * log (B / U.card) + (U \ R).card * (6 * log N) := by
  have hc : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hB : 0 < B := zero_lt_one.trans_le hb
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  let r := B / (U.card:ℝ)
  have hp : 0 < r := by unfold r; positivity
  let g := fun n => log (f n) - log r + 1
  have h₁ : ∑ n ∈ U ∩ R, g n ≤ (U.card:ℝ) := by
    calc
      _ ≤ ∑ n ∈ U ∩ R, f n / r := by
        refine sum_le_sum fun n h => ?_
        have h' := (hf n (mem_inter.mp h).1).1
        unfold g
        rw [← log_div h'.ne' hp.ne']
        linarith only [log_le_sub_one_of_pos (div_pos h' hp)]
      _ ≤ B / r := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun n h _ => hr n h)).trans havg) hp.le
      _ = _ := by unfold r; field_simp
  have h₂ : ∑ n ∈ U \ R, g n ≤ (U \ R).card * (6 * log N) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro n h
    obtain ⟨h₀,h₁'⟩ := hf n (Finset.mem_sdiff.mp h).1
    have hx := log_le_log h₀ h₁'
    rw [log_mul (by norm_num) (by positivity),log_pow] at hx
    norm_num at hx
    unfold g r
    rw [log_div hB.ne' hc.ne']
    linarith only [hx,hl,log_nonneg hb,log_le_log hc hu,
      log_le_sub_one_of_pos (show (0:ℝ) < 64 by norm_num)]
  have h := add_le_add h₁ h₂
  rw [sum_inter_add_sum_sdiff] at h
  unfold g r at h
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  linarith only [h]

theorem variational {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, U.Nonempty → ∀ q : ℕ, 1 ≤ q → q ≤ level N →
    ∀ W : Finset ℕ, legal N q W → ∀ w : Label → ℝ, test q W w →
    (∀ n ∈ U, 0 < w (point N q W n)) →
    (∑ n ∈ U, log (w (point N q W n))) ≤
      U.card * log (budget C N / U.card) + 3204 * unitError N * log N := by
  filter_upwards [PatternTransfer.uniform hc,sizes hc,floor_mass,ProfileSquares.asymptotics]
    with N h hsz hmin hn
  intro he D A hs ht U hu hne q hq hQ W hw w hw' hp
  obtain ⟨R,_,hl,hr⟩ := h he D A hs ht q hq hQ
  have hlt (n : ℕ) (h' : n ∈ U) := SwapMoment.below hs (hu h')
  have hsub : U ⊆ range N := fun n h' => mem_range.mpr (hlt n h')
  have hcard : (U.card:ℝ) ≤ N := by exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
  have hf (n : ℕ) (h' : n ∈ U) : 0 < w (point N q W n) ∧ w (point N q W n) ≤ 64 * (N:ℝ)^3 :=
    ⟨hp n h',individual hw' (valid N hq W n) (hmin he q hq hQ W hw n (hlt n h'))
      (fun _ hv => atom_pos he hq hw hv)⟩
  refine (log_total (f:=fun n => w (point N q W n)) hsz.1 hn.1 hcard hne hsz.2.1
    (average hc hn.2.1 hr hw hw') (fun n _ => hw'.1 _ (valid N hq W n)) hf).trans
      (add_le_add le_rfl ?_)
  have hl' := (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff_left R hu))).trans hl
  exact (mul_le_mul_of_nonneg_right hl' (mul_nonneg (by norm_num : (0:ℝ) ≤ 6)
    (Real.log_natCast_nonneg N))).trans_eq (by ring)

theorem large {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, U.Nonempty → scale N ≤ U.card →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    ∀ w : Label → ℝ, test q W w → (∀ n ∈ U, 0 < w (point N q W n)) →
    (U.card:ℝ) * exp ((∑ n ∈ U, log (w (point N q W n))) / U.card) ≤
      128 * coeff C * exp 1 * volume N := by
  filter_upwards [variational hc,sizes hc] with N h hs'
  intro he D A hs ht U hu hne hbig q hq hQ W hw w hw' hp
  have h₁ := h he D A hs ht U hu hne q hq hQ W hw w hw' hp
  have h₂ := hs'.2.2.trans hbig
  have h₃ := zero_lt_one.trans_le hs'.2.1
  have hc' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have h₄ : (∑ n ∈ U, log (w (point N q W n))) / U.card ≤ log (budget C N / U.card) + 1 :=
    (div_le_iff₀ hc').mpr (by linarith only [h₁,h₂])
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₄) hc'.le).trans_eq ?_
  rw [exp_add,exp_log (div_pos h₃ hc'),budget]
  field_simp

end
end PatternEntropy
