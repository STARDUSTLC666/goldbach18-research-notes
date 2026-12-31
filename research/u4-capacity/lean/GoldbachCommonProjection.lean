import GoldbachCommonCover

/-!
# Preserve the empirical distribution on the whole population

Moving nonunit residues to 1 mod q adds little to any cell with a retained
witness. This gives a pointwise estimate even for histograms built before
the deletion of the exceptional set.
-/

namespace CommonProjection
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors PatternLaw MaskAverage PatternAtoms ClassCapacity MaskCapacity CommonSet CommonAtoms PairedAsymptotic PatternScore PatternKL
open scoped Classical
noncomputable section

def off (q : ℕ) (S : Finset ℕ) := S.filter fun n => ¬q.Coprime (n % q)
def price (C : ℝ) := factor C + 192

theorem off_size {C : ℝ} {N q : ℕ} {D A : Finset ℕ} (hq : 1 ≤ q)
    (hQ : (q:ℝ) ≤ sqrt N) (hs : Shape N D A) (ht : Tests C N D A) :
    ((off q (D ∪ A)).card:ℝ) ≤ 3 * q * (tolerance C N + 1) := by
  have hd : off q D ⊆ Icc 1 q := by
    intro d h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hp := (hs.1 _ h₁).1
    have hh : ¬ q.Coprime d := by
      intro hc
      apply h₂
      change q.gcd (d % q) = 1
      rw [Nat.gcd_comm,← Nat.gcd_rec]
      exact hc
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_of_dvd hq
      (Classical.byContradiction fun he => hh (hp.coprime_iff_not_dvd.mpr he).symm)⟩
  have hd' : ((off q D).card:ℝ) ≤ q :=
    Nat.cast_le.mpr ((card_le_card hd).trans_eq (by simp))
  let g : ℕ → ℝ := fun n => if ¬ q.Coprime (n % q) then -1 else 0
  have hp : PeriodicAt q g := by
    intro a b h
    unfold g
    rw [show a % q = b % q from h]
  have hg (n : ℕ) : |g n| ≤ 1 := by unfold g; split <;> norm_num
  have he (S : Finset ℕ) : ∑ n ∈ S, g n = -((off q S).card:ℝ) := by
    unfold g off
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one]
  have h := component_transfer hs ht hq hQ hp hg
  rw [he,he,mul_one] at h
  have h₁ : off q (D ∪ A) ⊆ off q D ∪ off q A := by unfold off; grind
  have h₂ : ((off q (D ∪ A)).card:ℝ) ≤ ((off q D).card:ℝ) + ((off q A).card:ℝ) := by
    exact_mod_cast (card_le_card h₁).trans (card_union_le _ _)
  have h₃ : 0 ≤ (q:ℝ) * tolerance C N := by
    unfold tolerance
    have := log_natCast_nonneg N
    positivity
  linarith only [hd',h,h₂,h₃]

theorem absorb {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ n ∈ keep C N D A, ∀ q : ℕ, usable N q → ∀ W : Finset ℕ, legal N q W →
    ((off q (D ∪ A)).card:ℝ) ≤ 192 * CleanRows.volume N * atom q W (point N q W n) := by
  filter_upwards [properties hc,LocalSieve.short,ClassParameters.range_bound hc,
    PatternCost.estimate hc,CommonRows.payment hc,ProfileSquares.asymptotics]
    with N hv hshort hr hcost hpay hn
  intro he D A hs ht n hn' q hq W hw
  obtain ⟨hlt,_,hτ,_⟩ := hv D A hs q hq W n hn'
  let H := hits N W n
  have hH : H ⊆ W := filter_subset _ _
  have hg := (good_of hw).sub hH
  have hq' := hq.1
  have hv' : value H ≤ level N := hshort W hw.1 _ (Nat.sub_pos_of_lt hlt)
    (hτ.trans (pow_le_pow_right₀ hn.2.1 (by decide))) _ (value_dvd hH)
    (PatternLaw.prod_dvd hlt (good_of hw))
  have hu := (Nat.cast_le.mpr hq.2.1).trans hr.2.1
  have hX := hr.2.2
  have h₁ : (q:ℝ) ≤ (level N:ℝ)^4 :=
    (Nat.cast_le.mpr hq.2.1).trans (le_self_pow₀ hX (by decide))
  have htol : 0 ≤ tolerance C N + 1 := by unfold tolerance; have := log_natCast_nonneg N; positivity
  have h₂ := hpay (level N ^ 2) (one_le_pow₀ (positives hn.2.2.1).1) le_rfl
  rw [Nat.cast_pow] at h₂
  have h₃ : 1 ≤ 64 * log N * miss (W \ H) := by
    refine le_trans ?_ (hcost he q hq' W hw H hH)
    exact E_ge fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have h₄ : rate N ≤ base N := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hn.2.2.1) (pow_nonneg (log_natCast_nonneg _) _)
  refine (off_size hq' hu hs ht).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₁ htol).trans h₂)
    (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  have hp := unit_pos hg.pos
  have hqpos := unit_pos hq'
  have hprod : ((value H).totient:ℝ) * q.totient ≤ (level N:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr ((Nat.totient_le _).trans hv'))
      (Nat.cast_le.mpr ((Nat.totient_le _).trans hq.2.1)) hqpos.le (Nat.cast_nonneg _)
  have h₅ := h₄.trans (le_mul_of_one_le_right (base_nonneg hn.2.1) h₃)
  have h₆ : 0 ≤ rate N := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (log_natCast_nonneg _) _)
  change 3 * (rate N / (level N:ℝ)^2) ≤
    192 * (base N * log N) * (hit H * miss (W \ H) / q.totient)
  rw [hit_eq hg]
  field_simp
  linarith only [(mul_le_mul_of_nonneg_left hprod h₆).trans
    (mul_le_mul_of_nonneg_right h₅ (sq_nonneg _))]

theorem projected {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U ⊆ D ∪ A, ∀ n ∈ keep C N D A, ∀ q : ℕ, usable N q → ∀ W : Finset ℕ, legal N q W →
    countAt N q W U (point N q W n) ≤ price C * CleanRows.volume N * atom q W (point N q W n) := by
  filter_upwards [witness hc,CommonProjection.absorb hc] with N h ha
  intro he D A hs ht U hu n hn q hq W hw
  obtain ⟨hv,hb⟩ := h he D A hs ht n hn q hq W hw
  have ho := ha he D A hs ht n hn q hq W hw
  rw [unchanged hv] at ho ⊢
  have hsub : (U.filter fun a => point N q W a = sample N q W n) ⊆
      PatternAtoms.fiber N q W (sample N q W n) (D ∪ A) ∪ off q (D ∪ A) := by
    intro a h'
    obtain ⟨ha',heq⟩ := mem_filter.mp h'
    by_cases h' : q.Coprime (a % q)
    · have hval : sample N q W a ∈ space q W := mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq.1),h'⟩,mem_powerset.mpr (filter_subset _ _)⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hu ha',(unchanged hval).symm.trans heq⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hu ha',h'⟩)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  refine hh.trans ((add_le_add hb ho).trans_eq ?_)
  unfold budget price
  ring

end
end CommonProjection
