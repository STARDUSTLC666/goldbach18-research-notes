import GoldbachCommonProjection

/-!
# Different observations may choose different moduli and sets of primes

All frequencies are computed on the whole subset U, even when the rule
only chooses a given modulus at a single observation.
-/

namespace LocalChoice
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors PatternLaw MaskAverage PatternAtoms ClassCapacity MaskCapacity CommonSet CommonAtoms PairedAsymptotic PatternScore PatternKL CommonProjection
open scoped Classical
noncomputable section

def eligible (N : ℕ) (U : Finset ℕ) (q : ℕ → ℕ) (W : ℕ → Finset ℕ) :=
  ∀ n ∈ U, usable N (q n) ∧ legal N (q n) (W n)

def ratio (N : ℕ) (U : Finset ℕ) (q : ℕ → ℕ) (W : ℕ → Finset ℕ) (n : ℕ) :=
  density N (q n) (W n) U (point N (q n) (W n) n)

def gain (N : ℕ) (U : Finset ℕ) (q : ℕ → ℕ) (W : ℕ → Finset ℕ) :=
  (∑ n ∈ U, log (ratio N U q W n)) / U.card

theorem fixed (N q : ℕ) (W U : Finset ℕ) :
    gain N U (fun _ => q) (fun _ => W) = divergence N q W U := rfl

theorem price_pos (C : ℝ) : 128 * coeff C ≤ CommonProjection.price C := by
  unfold CommonProjection.price factor CommonRows.constant coeff extra
  linarith

theorem local_total {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, U.Nonempty → ∀ (q : ℕ → ℕ) (W : ℕ → Finset ℕ), eligible N U q W →
      ∑ n ∈ U ∩ keep C N D A, ratio N U q W n ≤ CommonProjection.price C * CleanRows.volume N := by
  filter_upwards [projected hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht U hu hne q W hfit
  have hp : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  let B := CommonProjection.price C * CleanRows.volume N
  have hb : 0 ≤ B := mul_nonneg
    ((mul_nonneg (by norm_num : (0:ℝ) ≤ 128) (coeff_pos hc).le).trans (price_pos C))
    (SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1).le
  have h₁ (n : ℕ) (hv : n ∈ U ∩ keep C N D A) : ratio N U q W n ≤ B / U.card := by
    obtain ⟨h₀,hR⟩ := mem_inter.mp hv
    obtain ⟨hq,hw⟩ := hfit n h₀
    have ha := atom_pos he hq.1 hw (valid N hq.1 (W n) n)
    unfold ratio density
    rw [div_le_iff₀ ha,div_le_iff₀ hp,div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']
    exact h he D A hs ht U hu n hR (q n) hq (W n) hw
  refine (sum_le_sum h₁).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left))
    (div_nonneg hb hp.le)).trans_eq (mul_div_cancel₀ B hp.ne')

theorem entropy {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, U.Nonempty → ∀ (q : ℕ → ℕ) (W : ℕ → Finset ℕ), eligible N U q W →
    ∑ n ∈ U, log (ratio N U q W n) ≤
      U.card * log (CommonProjection.price C * CleanRows.volume N / U.card) +
        42 * unitError N * log N := by
  filter_upwards [local_total hc,PatternEntropy.sizes hc,PatternScore.floor_mass,
    CommonSet.loss hc,ProfileSquares.asymptotics] with N h hsz hmin hl hn
  intro he D A hs ht U hu hne q W hfit
  have hlt (n : ℕ) (h' : n ∈ U) := SwapMoment.below hs (hu h')
  have hsub : U ⊆ range N := fun n h' => mem_range.mpr (hlt n h')
  have hcard : (U.card:ℝ) ≤ N := by exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
  have hf (n : ℕ) (h' : n ∈ U) : 0 < ratio N U q W n ∧ ratio N U q W n ≤ 64 * (N:ℝ)^3 := by
    obtain ⟨hq,hw⟩ := hfit n h'
    obtain ⟨h₁,h₂⟩ := PatternKL.admits he hq.1 hw hne
    exact ⟨h₂ n h',PatternEntropy.individual h₁ (valid N hq.1 (W n) n)
      (hmin he _ hq.1 hq.2.1 _ hw n (hlt n h')) (fun _ hv => atom_pos he hq.1 hw hv)⟩
  have hB := hsz.2.1.trans (mul_le_mul_of_nonneg_right (price_pos C)
    (SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1).le)
  refine (PatternEntropy.log_total hsz.1 hn.1 hcard hne hB (h he D A hs ht U hu hne q W hfit)
    (fun n h => (hf n (mem_inter.mp h).1).1.le) hf).trans (add_le_add le_rfl ?_)
  have hs' : U \ (U ∩ keep C N D A) ⊆ (D ∪ A) \ keep C N D A := by grind
  have hl' := (Nat.cast_le.mpr (card_le_card hs')).trans (hl D A hs ht)
  exact (mul_le_mul_of_nonneg_right hl' (mul_nonneg (by norm_num : (0:ℝ) ≤ 6)
    (Real.log_natCast_nonneg N))).trans_eq (by ring)

theorem large {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, U.Nonempty → scale N ≤ U.card →
    ∀ (q : ℕ → ℕ) (W : ℕ → Finset ℕ), eligible N U q W →
    (U.card:ℝ) * exp (gain N U q W) ≤ CommonProjection.price C * exp 1 * CleanRows.volume N := by
  filter_upwards [entropy hc,PatternEntropy.sizes hc,ProfileSquares.asymptotics] with N h hs' hn
  intro he D A hs ht U hu hne hbig q W hfit
  have h₁ := h he D A hs ht U hu hne q W hfit
  have h₂ := hs'.2.2.trans hbig
  have h₃ := zero_lt_one.trans_le (hs'.2.1.trans (mul_le_mul_of_nonneg_right
    (price_pos C) (SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1).le))
  have hc' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hp : 0 ≤ unitError N * log N := mul_nonneg (div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (log_natCast_nonneg _) _)) (log_natCast_nonneg _)
  have h₄ : gain N U q W ≤ log (CommonProjection.price C * CleanRows.volume N / U.card) + 1 :=
    (div_le_iff₀ hc').mpr (by linarith only [h₁,h₂,hp])
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₄) hc'.le).trans_eq ?_
  rw [exp_add,exp_log (div_pos h₃ hc')]
  field_simp

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, ∀ (q : ℕ → ℕ) (W : ℕ → Finset ℕ), eligible N U q W →
    log (log N) - log (log (log N)) ≤ gain N U q W → (U.card:ℝ) ≤ K * scale N := by
  let M := CommonProjection.price C * exp 1
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [large hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht U hu q W hfit hd
  have hF := MarkedUniform.scale_nonneg N
  have h₀ := le_mul_of_one_le_left hF (le_max_left (1:ℝ) M)
  rcases le_or_gt (U.card:ℝ) (scale N) with hx|hx
  · exact hx.trans h₀
  have hne := card_pos.mp (Nat.cast_pos.mp (hF.trans_lt hx))
  have h₁ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd)
    (Nat.cast_nonneg (α:=ℝ) U.card)).trans (h he D A hs ht U hu hne hx.le q W hfit)
  have hp := zero_lt_one.trans_le hn.2.1
  have hr := zero_lt_one.trans_le hn.2.2.1
  rw [Real.exp_sub,Real.exp_log hp,Real.exp_log hr,CleanRows.volume] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)
  rw [← base_scale]
  field_simp at h₁
  unfold M
  linarith only [h₁]

end
end LocalChoice
