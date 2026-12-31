import GoldbachCommonRows

/-!
# A single retained subset of the original swap

The choice is independent of the modulus, of the observed primes and of
the statistic. The two cleanups at the endpoints ensure reduced residues.
-/

namespace CommonSet
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors PatternLaw MaskAverage PatternAtoms ClassCapacity MaskCapacity
open scoped Classical
noncomputable section

def usable (N q : ℕ) := 1 ≤ q ∧ q ≤ level N ∧ tau q ≤ (log N)^16

def giant (N : ℕ) := (range N).filter fun n => (log N)^6 < tau (N-n)

def exceptions (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  (bad C N A ∪ giant N) ∪ (abandoned C N A ∪ Icc 1 (level N))

def keep (C : ℝ) (N : ℕ) (D A : Finset ℕ) := (D ∪ A) \ exceptions C N A

theorem divisor_sum {M N : ℕ} (hl : 1 ≤ log N) (hM : 1 ≤ M) (hu : M ≤ N) :
    ∑ x ∈ Icc 1 M, tau x ≤ 2 * M * log N := by
  have h := moment_bound 1 M hM
  norm_num at h
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le (α:=ℝ) |>.mpr hu)
  linarith only [h,mul_le_mul_of_nonneg_left (by linarith : 1 + log M ≤ 2 * log N)
    (Nat.cast_nonneg (α:=ℝ) M)]

theorem most :
    ∀ᶠ N : ℕ in atTop, (((Icc 1 (level N)).filter fun q => ¬ usable N q).card:ℝ) ≤
      2 * level N / (log N)^15 := by
  filter_upwards [ProfileSquares.asymptotics,ClassParameters.range_bound (C:=0) le_rfl] with N h ht
  have hp := zero_lt_one.trans_le h.2.1
  have hu : level N ≤ N := Nat.cast_le (α:=ℝ) |>.mp
    (ht.2.1.trans (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast h.1) (by decide)⟩))
  let S := (Icc 1 (level N)).filter fun q => ¬usable N q
  have hw (q : ℕ) (hq : q ∈ S) : (log N)^16 ≤ tau q := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    exact le_of_not_ge fun ht => h₂ ⟨(mem_Icc.mp h₁).1,(mem_Icc.mp h₁).2,ht⟩
  have hs : S ⊆ Icc 1 (level N) := filter_subset _ _
  have h₁ := (sum_le_sum hw).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => tau_pos _)).trans (divisor_sum h.2.1 (positives h.2.2.1).1 hu))
  rw [sum_const,nsmul_eq_mul,pow_succ,← mul_assoc] at h₁
  exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right h₁ hp)

theorem giant_bound {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N) :
    ((giant N).card:ℝ) ≤ 2 * unitError N := by
  have hp := zero_lt_one.trans_le hl
  have ht (n : ℕ) (h : n ∈ giant N) : (log N)^6 ≤ tau (N-n) := (mem_filter.mp h).2.le
  have hu : ∑ n ∈ giant N, tau (N-n) ≤ ∑ x ∈ Icc 1 N, tau x := by
    refine sum_le_sum_of_injOn (fun n => N-n) ?_ (image_subset_iff.mpr ?_)
      (fun _ _ => le_rfl) (fun i _ _ => tau_pos _)
    · intro a ha b hb he
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      change N-a = N-b at he
      omega
    exact fun a ha => mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_range.mp (mem_filter.mp ha).1),Nat.sub_le _ _⟩
  have h := (sum_le_sum ht).trans (hu.trans (divisor_sum hl hn le_rfl))
  rw [sum_const,nsmul_eq_mul,pow_succ,← mul_assoc] at h
  rw [unitError,← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right h hp)

theorem loss {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    (((D ∪ A) \ keep C N D A).card:ℝ) ≤ 7 * unitError N := by
  filter_upwards [ProfileSquares.asymptotics,CommonErrors.size hc,omitted hc,ClassParameters.levels]
    with N h hb ho hh
  intro D A hs ht
  have hp := zero_lt_one.trans_le h.2.1
  have hx : ((Icc 1 (level N)).card:ℝ) ≤ unitError N := by
    have h₀ : (1:ℝ) ≤ level N := by exact_mod_cast (positives h.2.2.1).1
    rw [Nat.card_Icc,Nat.add_sub_cancel,unitError,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (level N:ℝ)^2 := (mul_le_mul_of_nonneg_left hh.2.2.1
        (Nat.cast_nonneg _)).trans_eq (sq _).symm
      _ ≤ Real.sqrt N := (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 8)).trans (level_power h.1)
      _ ≤ N := Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast h.1) (by decide)⟩
  have ha : ((abandoned C N A).card:ℝ) ≤ 2 * unitError N := by
    rw [unitError,← mul_div_assoc]
    exact (ho D A hs ht).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ h.2.1 (by decide)))
  have hsub : (D ∪ A) \ keep C N D A ⊆ exceptions C N A := by unfold keep; grind
  have h₀ := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr h₀
  push_cast at h₁
  linarith only [h₁,hb D A hs ht,ha,hx,giant_bound h.1 h.2.1]

theorem properties {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A →
    ∀ q : ℕ, usable N q → ∀ W : Finset ℕ, ∀ n ∈ keep C N D A,
    n < N ∧ n ∉ bad C N A ∧ tau (N-n) ≤ (log N)^6 ∧ sample N q W n ∈ space q W := by
  filter_upwards [ClassParameters.range_bound (show 0 ≤ extra C by unfold extra; positivity)]
    with N hh
  intro D A hs q hq W n hn
  obtain ⟨hm,hnot⟩ := Finset.mem_sdiff.mp hn
  have hlt := SwapMoment.below hs hm
  have h₀ (h : n ∈ bad C N A) := hnot (mem_union_left _ (mem_union_left _ h))
  have ht : tau (N-n) ≤ (log N)^6 := by
    by_contra! h
    exact hnot (mem_union_left _ (mem_union_right _
      (show n ∈ giant N from mem_filter.mpr ⟨mem_range.mpr hlt,h⟩)))
  obtain ⟨hq',hQ,_⟩ := hq
  refine ⟨hlt,h₀,ht,?_⟩
  rcases mem_union.mp hm with hd|ha
  · have hp := (hs.1 _ hd).1
    have hcop : q.Coprime n := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      exact hnot (mem_union_right _ (mem_union_right _
        (mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hq' h).trans hQ⟩)))
    have hu : q.Coprime (n % q) := by
      change q.gcd (n % q) = 1
      rw [Nat.gcd_comm,← Nat.gcd_rec]
      exact hcop
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq'),hu⟩,
      mem_powerset.mpr (filter_subset _ _)⟩
  have ha' : n ∈ balanced (extra C) N A := by
    by_contra h
    exact hnot (mem_union_right _ (mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)))
  exact inside hh.1 ha' hq' hQ W

end
end CommonSet
