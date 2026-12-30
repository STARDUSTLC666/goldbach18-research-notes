import GoldbachFree

/-!
# Original U4, estimates for intermediate prime factors of the complements

MaskCapacity.capacity allows an arbitrary common set of prime factors.
WindowTail.lower_tail controls the number with few factors in a prescribed interval.
WindowReduction.exact_window is an equivalence, with its right-hand side open.
WindowSpread.dichotomy gives a necessary condition on large swaps.
-/

/-!
# Changing the auxiliary target in the quadratic form

The integer N in the swap and character tests is never changed.
For a finite prime set B, the auxiliary M is zero at primes in B
and agrees with N modulo all other primes up to z.
-/
namespace MaskedTarget
open Finset PrimeFamilies SieveDiagonal SquareSieve DivisorMoments
noncomputable section

structure Auxiliary (N z : ℕ) (B : Finset ℕ) (M : ℕ) : Prop where
  ge : N ≤ M
  even : Even M
  factors : M.primeFactors = N.primeFactors ∪ B
  vanish : ∀ p ∈ B, p ∣ M
  same : ∀ p ∈ z.primesLE, p ∉ B → M ≡ N [MOD p]

theorem build {N : ℕ} (hn : 1 ≤ N) (he : Even N) (z : ℕ) {B : Finset ℕ} (hb : good B) :
    ∃ M, Auxiliary N z B M := by
  let T := z.primesLE \ B
  have ht : good T := fun _ hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hc : (PrimeFamilies.value B).Coprime (PrimeFamilies.value T) := by
    by_contra h
    obtain ⟨p,hp,hb',ht'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have h₁ := Nat.mem_primeFactors.mpr ⟨hp,hb',hb.pos.ne'⟩
    have h₂ := Nat.mem_primeFactors.mpr ⟨hp,ht',ht.pos.ne'⟩
    rw [hb.pf] at h₁
    rw [ht.pf] at h₂
    exact (mem_sdiff.mp h₂).2 h₁
  let k := (PrimeFamilies.value T).totient
  have hk : 0 < k := Nat.totient_pos.mpr ht.pos
  let a := PrimeFamilies.value B ^ k
  have ha : 0 < a := pow_pos hb.pos _
  have hf : (N*a).primeFactors = N.primeFactors ∪ B := by
    rw [Nat.primeFactors_mul (by omega) ha.ne']
    unfold a
    rw [Nat.primeFactors_pow _ hk.ne',hb.pf]
  refine ⟨N*a,Nat.le_mul_of_pos_right N ha,he.mul_right a,hf,?_,?_⟩
  · intro p hp
    exact (Nat.mem_primeFactors.mp (hf.symm ▸ mem_union_right N.primeFactors hp :
      p ∈ (N*a).primeFactors)).2.1
  · intro p hp hpb
    have hd : p ∣ PrimeFamilies.value T := dvd_prod_of_mem (fun i => i)
      (show p ∈ T from mem_sdiff.mpr ⟨hp,hpb⟩)
    simpa only [mul_one] using ((Nat.ModEq.pow_totient hc).of_dvd hd).mul_left N

variable {N z M : ℕ} {B : Finset ℕ} (a : Auxiliary N z B M)

include a in
theorem support {n p : ℕ} (hn : n ≤ N) (hp : p ∈ z.primesLE)
    (hd : p ∣ n*(M-n)) : p ∣ n ∨ p ∉ B ∧ p ∣ N-n := by
  rcases (Nat.mem_primesLE.mp hp).2.dvd_mul.mp hd with h|h
  · exact Or.inl h
  by_cases hb : p ∈ B
  · apply Or.inl
    have hmn := hn.trans a.ge
    have hx : p ∣ (M-n)+n := by rw [Nat.sub_add_cancel hmn]; exact a.vanish p hb
    exact (Nat.dvd_add_right h).mp hx
  · exact Or.inr ⟨hb,((Nat.ModEq.sub_right (hn.trans a.ge) hn (a.same p hp hb)).dvd_iff
      (dvd_refl _)).mp h⟩

include a in
theorem preserve {d n : ℕ} (hn : n ∈ Ioo 0 N) (hd : d ≤ z) (hs : Squarefree d)
    (h : d ∣ n*(M-n)) : d ∣ n*(N-n) := by
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hn
  have hm := (Nat.mul_pos h₁ (Nat.sub_pos_of_lt h₂)).ne'
  apply (dvd_value hs hm).mpr
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hl : p ∈ z.primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors hp).trans hd,hpr⟩
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hm⟩
  rcases support a h₂.le hl (hpd.trans h) with h'|⟨_,h'⟩
  · exact dvd_mul_of_dvd_left h' _
  · exact dvd_mul_of_dvd_right h' _

def passes (N z d : ℕ) (B : Finset ℕ) : Prop :=
  ∀ p ∈ z.primesLE, p ∣ N-d → p ∈ B

theorem majorizes (hz : 1 ≤ z) {d : ℕ} (hp : d.Prime) (hd : d < N)
    (hl : z < d) (hb : passes N z d B) :
    ((coeffs a.even hz).kernel M).weight d = 1 := by
  let w := coeffs a.even hz
  have hm := hd.le.trans a.ge
  have hnone (e : ℕ) (he : e ∈ Icc 1 z) (h₁ : e ≠ 1) : ¬e ∣ d*(M-d) := by
    intro h
    have hq := Nat.minFac_prime h₁
    have hle := (Nat.minFac_le (mem_Icc.mp he).1).trans (mem_Icc.mp he).2
    have hh := Nat.mem_primesLE.mpr ⟨hle,hq⟩
    rcases support a hd.le hh ((Nat.minFac_dvd e).trans h) with h'|⟨h',h''⟩
    · exact (hle.trans_lt hl).ne ((hp.eq_one_or_self_of_dvd _ h').resolve_left hq.ne_one)
    · exact h' (hb _ hh h'')
  change (w.kernel M).weight d = 1
  rw [w.value,Coeff.linear,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hz⟩)]
  · simp [w.atom_dvd hm,w.unit]
  · intro e he h₁
    simp [w.atom_dvd hm,hnone e he h₁]

theorem divisor_bound (hz : 1 ≤ z) {n : ℕ} (hn : n ∈ Ioo 0 N) :
    |(coeffs a.even hz).linear M n| ≤ tau (n*(N-n)) := by
  let w := coeffs a.even hz
  obtain ⟨hx,hy⟩ := mem_Ioo.mp hn
  have hn' : n*(N-n) ≠ 0 := (Nat.mul_pos hx (Nat.sub_pos_of_lt hy)).ne'
  have h (d : ℕ) (hd : d ∈ Icc 1 z) :
      |w.atom M d n| ≤ if d ∣ n*(N-n) then (1:ℝ) else 0 := by
    split
    · exact w.atom_bound M n hd
    next h' =>
      rw [w.atom_dvd (hy.le.trans a.ge)]
      by_cases hs : Squarefree d
      · have hh : ¬d ∣ n*(M-n) := fun hh => h' (preserve a hn (mem_Icc.mp hd).2 hs hh)
        simp [hh]
      · simp [w,coeffs,coef,hs]
  change |w.linear M n| ≤ _
  unfold Coeff.linear
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn'⟩))

end
end MaskedTarget

/-!
# Transferring the masked kernel without changing the original character tests
-/
namespace MaskedTarget
open Finset Real Filter SquareSieve DivisorMoments SieveDiagonal SieveFamily
  PairedAsymptotic PairedBound SemiprimeReduction CharacterTransfer PeriodicSieve
  MarkedUniform ExplicitCertificates SwapAveraging
noncomputable section
open scoped Classical

section
variable {N z M : ℕ} {B : Finset ℕ} (a : Auxiliary N z B M)

theorem moment_raw (hp : 1 ≤ z) (hn : 1 ≤ N) :
    ∑ n ∈ range N, (((coeffs a.even hp).kernel M).weight n)^2 ≤
      (z:ℝ)^4 + (N:ℝ)*(1+Real.log N)^255 := by
  have he : range N = insert 0 (Ioo 0 N) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ioo]
    omega
  rw [he,sum_insert (by simp)]
  have heq (n : ℕ) : (((coeffs a.even hp).kernel M).weight n)^2 = |(coeffs a.even hp).linear M n|^4 := by
    rw [Coeff.value,pow_abs,show (4:ℕ) = 2*2 by decide,pow_mul,abs_of_nonneg (sq_nonneg _)]
  simp_rw [heq]
  refine add_le_add (pow_le_pow_left₀ (abs_nonneg _) (Coeff.trivial _ _ _) _) ?_
  exact (sum_le_sum (fun n h => pow_le_pow_left₀ (abs_nonneg _)
    (divisor_bound a hp h) 4)).trans (reflected_moment N hn)

theorem moment (hp : 1 ≤ z) (hn : 1 ≤ N) (hz : ((z^2:ℕ):ℝ)^8 ≤ Real.sqrt N)
    (hL : (2:ℝ)^256 ≤ Real.log N) :
    ∑ n ∈ range N, (((coeffs a.even hp).kernel M).weight n)^2 ≤ (N:ℝ)*(Real.log N)^256 := by
  have hL' : 1 ≤ Real.log N := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hL
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hp
  have hsmall : (z:ℝ)^4 ≤ (N:ℝ) := by
    rw [Nat.cast_pow,← pow_mul] at hz
    exact (pow_le_pow_right₀ hz' (by decide : 4 ≤ 2*8)).trans (hz.trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hn' (by decide)⟩))
  have h₁ : (1:ℝ) ≤ (1+Real.log N)^255 := one_le_pow₀ (by linarith only [hL'])
  have h₂ := pow_le_pow_left₀ (by linarith only [hL'] : 0 ≤ 1+Real.log N)
    (by linarith only [hL'] : 1+Real.log N ≤ 2*Real.log N) 255
  have h₃ : 2*(1+Real.log N)^255 ≤ (Real.log N)^256 := by
    refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_pow,← mul_assoc,← pow_succ',pow_succ' (Real.log N) 255]
    exact mul_le_mul_of_nonneg_right hL (pow_nonneg (zero_le_one.trans hL') _)
  refine (moment_raw a hp hn).trans ?_
  have h₄ := hsmall.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) h₁)
  refine (add_le_add h₄ le_rfl).trans ?_
  rw [← mul_add,← two_mul]
  exact mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)


end

theorem mass_uniform :
    ∀ᶠ N : ℕ in atTop, 1 ≤ levelZ N ∧ (∀ M : ℕ, 1 ≤ M → Even M →
      (Real.log N)^2 ≤ 2097152 * EulerBounds.E M.primeFactors * total M (levelZ N)) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => Real.exp (Real.log N / 512)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ) < 512))
  have ht : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hw := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 1024),
    hx.eventually (eventually_ge_atTop 2),ht.eventually (eventually_gt_atTop 1),
    hw.eventually FactorLoss.logsum_le] with N _hn hL hX ht' hs
  refine ⟨one_le_pow₀ ht'.le,?_⟩
  intro M hM he
  change 1024 ≤ Real.log N at hL
  change FactorLoss.W (PrimeBand.primes (cutoff N)) ≤ 3 * Real.log (cutoff N) at hs
  rw [PrimeBand.primes,Nat.floor_natCast] at hs
  have h₁ := (PrimeBand.log_floor hX).1
  rw [Real.log_exp] at h₁
  change Real.log N / 512 - 1 ≤ Real.log (cutoff N) at h₁
  have h₂ : Real.log N ≤ 1024 * Real.log (cutoff N) := by linarith
  have ha := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (EulerBounds.lower ht'.le) 2
  have hb := (ha.trans (SieveMass.compare_prod he hM)).trans
    (mul_le_mul_of_nonneg_right (SieveMass.truncated he ht' hs)
      (zero_le_one.trans (UniformPairs.factor_one M)))
  unfold levelZ
  linarith [pow_le_pow_left₀ (Real.log_natCast_nonneg _) h₂ 2]

theorem sharp_transfer {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℝ, 0 < M → ∀ (Q : ℕ) (k : Kernel Q),
      (Q:ℝ)^8 ≤ Real.sqrt N →
      k.energy ≤ M * Real.log (Real.log N) / (Real.log N)^2 →
      ∑ n ∈ range N, (k.weight n)^2 ≤ (N:ℝ)*(Real.log N)^260 →
      (Q:ℝ) ≤ lower (C+264) N ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        2*(Q:ℝ) + (∑ d ∈ D, k.weight d) ≤ 10*(N:ℝ)/(Real.log N)^4 + 6*M*(2*(C+264)+12)*scale N := by
  let U := C + 264
  have hU : 0 ≤ U := by unfold U; linarith
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [scale_bound U,CapacityUpper.lower_wide U,
    (CapacityUpper.lower_grows U).eventually (eventually_ge_atTop K),
    hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with N hb hwide hy hl hll hn
  intro M hM Q k hQ hE hS
  change 1 ≤ Real.log N at hl
  change 1 ≤ Real.log (Real.log N) at hll
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl' : 0 < Real.log N := by linarith
  have hll' : 0 < Real.log (Real.log N) := by linarith
  have hh := (price hU hl hN.le).1
  have hcut := wide_cut hU hl hQ hb
  have hlow : (Q:ℝ) ≤ lower U N := by
    refine le_trans ?_ hcut
    rcases Q.eq_zero_or_pos with h|h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h : (1:ℝ) ≤ Q) (by decide)
  refine ⟨hlow,?_⟩
  intro D A hs ht
  have hw := (hband _ hy _ hh).2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower U N) (Real.sqrt N) ≤
      (2*U+12) * Real.log (Real.log N) := by linarith
  have hfin := weighted_bound hs ht hN hl hlow (by linarith) hh hwide hb
    (by positivity) hE
  have htail := marked_tail hC hl hN.le hS
  have ho := overhead hC (show C ≤ U by unfold U; linarith) hl hN.le hcut
  have hmain := main_cost hM.le hl hll hweight
  change _ ≤ 10*(N:ℝ)/(Real.log N)^4 + 6*M*(2*U+12)*scale N
  change Real.sqrt (lower U N * (tolerance C N + 1) * _) ≤ _ at htail
  rw [show 10*(N:ℝ)/(Real.log N)^4 = 2*(N:ℝ)/(Real.log N)^4 + 8*(N:ℝ)/(Real.log N)^4 by ring]
  linarith only [hfin,htail,ho,hmain]

end
end MaskedTarget

/-!
# A bound for an arbitrary common set of allowed prime factors

The uniformity in B allows B to depend on the whole swap.
-/
namespace MaskCapacity
open Finset Real Filter MaskedTarget SieveDiagonal PrimeFamilies
  PairedAsymptotic MarkedUniform CharacterTransfer SwapAveraging OneSmall EulerBounds
open scoped Classical
noncomputable section

def selected (N : ℕ) (B D : Finset ℕ) := D.filter (fun d => passes N (levelZ N) d B)
def base (N : ℕ) := (N:ℝ)*Real.log (Real.log N)/(Real.log N)^3

theorem base_scale (N : ℕ) : Real.log (Real.log N)*base N = scale N := by
  unfold base scale
  ring

theorem base_nonneg {N : ℕ} (hl : 1 ≤ Real.log N) : 0 ≤ base N := by
  have := Real.log_nonneg hl
  have := zero_le_one.trans hl
  unfold base
  positivity

theorem E_ge {B : Finset ℕ} (hb : good B) : 1 ≤ E B :=
  one_le_prod₀ (fun p hp => factor_ge (hb p hp))

theorem count {N M : ℕ} {D A B : Finset ℕ}
    (a : Auxiliary N (levelZ N) B M) (hz : 1 ≤ levelZ N) (hs : Shape N D A) :
    ((selected N B D).card:ℝ) ≤ 2*((levelZ N ^ 2:ℕ):ℝ) +
      ∑ d ∈ D, ((coeffs a.even hz).kernel M).weight d := by
  let k := (coeffs a.even hz).kernel M
  let G := D.filter (fun n => k.weight n = 1)
  have hsub : selected N B D ⊆ Icc 1 (levelZ N) ∪ G := by
    intro d hd
    obtain ⟨hm,h⟩ := mem_filter.mp hd
    obtain ⟨hp,hlt⟩ := hs.1 _ hm
    rcases le_or_gt d (levelZ N) with hle|hl
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp.pos,hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,majorizes a hz hp hlt hl h⟩)
  have hcard : (selected N B D).card ≤ levelZ N + G.card := by
    simpa using (card_le_card hsub).trans (card_union_le _ _)
  have hsum : (G.card:ℝ) ≤ ∑ d ∈ D, k.weight d := by
    have h : ∑ _d ∈ G, (1:ℝ) = ∑ d ∈ G, k.weight d :=
      sum_congr rfl (fun d hd => (mem_filter.mp hd).2.symm)
    simpa using h.trans_le (sum_le_sum_of_subset_of_nonneg (show G ⊆ D from filter_subset _ _)
      (fun d _ _ => k.positive d))
  have hle : (levelZ N:ℝ) ≤ ((levelZ N ^ 2:ℕ):ℝ) :=
    Nat.cast_le.mpr (le_self_pow₀ hz (by decide))
  have h₁ : ((selected N B D).card:ℝ) ≤ (levelZ N:ℝ) + G.card := by exact_mod_cast hcard
  exact h₁.trans (add_le_add (by linarith [Nat.cast_nonneg (α:=ℝ) (levelZ N)]) hsum)

theorem capacity {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B : Finset ℕ, good B → N.primeFactors ⊆ B →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((selected N B D).card:ℝ) ≤ constant C * E B * base N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [sharp_transfer hC,mass_uniform,eventually_ge_atTop 1,
    hg.eventually (eventually_ge_atTop ((2:ℝ)^256)),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)]
    with N ht hm hn hL hll
  intro he B hb hsub D A hs hχ
  change (2:ℝ)^256 ≤ Real.log N at hL
  change 1 ≤ Real.log (Real.log N) at hll
  have hl : 1 ≤ Real.log N := le_trans (by norm_num) hL
  have hl' := zero_lt_one.trans_le hl
  have hll' := zero_lt_one.trans_le hll
  obtain ⟨M,a⟩ := build hn he (levelZ N) hb
  obtain ⟨hz,hg'⟩ := hm
  have hf := hg' M (hn.trans a.ge) a.even
  rw [a.factors,union_eq_right.mpr hsub] at hf
  have hp := SieveFamily.total_pos a.even hz
  have hE := E_ge hb
  have hE' := zero_lt_one.trans_le hE
  let c := 2097152 * E B / Real.log (Real.log N)
  have hc : 0 < c := by unfold c; positivity
  let k := (coeffs a.even hz).kernel M
  have hk : k.energy ≤ c * Real.log (Real.log N) / (Real.log N)^2 := by
    refine (FiniteEnergy.Diagonal.bound (diagonal a.even hz)).trans ?_
    rw [diagonal_mass,show c * Real.log (Real.log N) = 2097152 * E B from
      div_mul_cancel₀ _ hll'.ne',div_le_div_iff₀ hp (sq_pos_of_pos hl'),one_mul]
    exact hf
  have hq := ExplicitCertificates.level hn
  have hmoment : ∑ n ∈ range N, (k.weight n)^2 ≤ (N:ℝ)*(Real.log N)^260 :=
    (moment a hz hn hq hL).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (by decide)) (Nat.cast_nonneg _))
  have h₁ := (count a hz hs).trans ((ht c hc _ k hq hk hmoment).2 D A hs hχ)
  have h₂ : 10*(N:ℝ)/(Real.log N)^4 ≤ 10*E B*base N := by
    unfold base
    have h : 1 ≤ E B * Real.log (Real.log N) * Real.log N :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE hll) hl
    field_simp
    linarith only [h]
  refine h₁.trans ((add_le_add h₂ le_rfl).trans_eq ?_)
  rw [← base_scale]
  unfold c constant
  field_simp

end
end MaskCapacity

/-!
# A moveable lower endpoint for the remaining prime factors
-/
namespace LogWindow
open Finset Real Filter PrimeFamilies EulerBounds FactorLoss TruncatedProducts
  PrimeBand MaskCapacity PairedAsymptotic OneSmall CharacterTransfer
  SwapAveraging MarkedUniform
noncomputable section
open scoped Classical

theorem euler {B : Finset ℕ} (hb : good B) : E B ≤ 8 + 8*W B := by
  have hw : 0 ≤ W B := sum_nonneg (fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  let Y := Real.exp (1+2*W B)
  have hY : 1 < Y := Real.one_lt_exp_iff.mpr (by positivity)
  have hy : Real.log Y = 1+2*W B := Real.log_exp _
  let r := fun p => recip p / (1 + recip p)
  have ht : 2 * (∑ p ∈ B, Real.log p * r p) ≤ Real.log Y := by
    have ha : (∑ p ∈ B, Real.log p * r p) ≤ W B := by
      refine sum_le_sum (fun p _ => ?_)
      rw [div_eq_mul_inv]
      have hr : 0 ≤ recip p := by unfold recip; positivity
      exact mul_le_mul_of_nonneg_left (div_le_self hr (le_add_of_nonneg_right hr))
        (Real.log_natCast_nonneg p)
    linarith
  have hc := cut hb recip r (fun p _ => by unfold recip; positivity)
    (fun p _ => (div_mul_cancel₀ (recip p) (show 1 + recip p ≠ 0 by unfold recip; positivity)).symm)
    hY ht
  have he := EulerBounds.compare hb hb.pos (fun p hp =>
    Nat.le_of_dvd hb.pos (dvd_prod_of_mem (fun i => i) hp))
  have hp := part_le hb hY.le
  linarith

theorem w_subset {B S : Finset ℕ} (h : B ⊆ S) : W B ≤ W S :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))

theorem w_union (B S : Finset ℕ) : W (B ∪ S) ≤ W B + W S := by
  have h : W (B ∪ S) + W (B ∩ S) = W B + W S := Finset.sum_union_inter
  have h' : 0 ≤ W (B ∩ S) := sum_nonneg (fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  linarith

def allowed (N k : ℕ) := N.primeFactors ∪ primes ((Real.log N)^k)
def costK (k : ℕ) : ℝ := 40 + 24*k
def window (N k : ℕ) := allSmall N \ allowed N k

theorem good_allowed (N k : ℕ) : good (allowed N k) :=
  (good.factors N).union (fun _ hp => (Nat.mem_primesLE.mp hp).2)

theorem mem_window {N k p : ℕ} (hn : 1 ≤ N) :
    p ∈ window N k ↔ p.Prime ∧ (Real.log N)^k < p ∧ p ≤ levelZ N ∧ ¬p ∣ N := by
  have hx := Real.log_natCast_nonneg N
  rw [window,allSmall,allowed,Finset.mem_sdiff,Finset.mem_union,Nat.mem_primesLE,
    Nat.mem_primeFactors,PrimeBand.mem_primes (pow_nonneg hx k)]
  grind

theorem cost_bound :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      E (allowed N k) ≤ costK k * Real.log (Real.log N) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp FactorLoss.logsum_le
  filter_upwards [eventually_ge_atTop 1,hg.eventually (eventually_ge_atTop K),
    hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)]
    with N hn hK' hl hll
  change K ≤ Real.log N at hK'
  change 1 ≤ Real.log N at hl
  change 1 ≤ Real.log (Real.log N) at hll
  intro k hk
  have hl' := zero_lt_one.trans_le hl
  have ha := split_bound hn hl'
  rw [div_self hl'.ne'] at ha
  have hw := hK _ (hK'.trans (le_self_pow₀ hl (show k ≠ 0 by omega)))
  rw [Real.log_pow] at hw
  have hu : W (allowed N k) ≤ W N.primeFactors + W (primes ((Real.log N)^k)) := w_union _ _
  unfold costK
  linarith only [euler (good_allowed N k),hu,hw,ha,hK _ hK',hll]

theorem small_cost :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ allSmall N, E S ≤ 32 * Real.log N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,hg.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually FactorLoss.logsum_le]
    with N hn hl hw
  change 1 ≤ Real.log N at hl
  change W (PrimeBand.primes N) ≤ 3 * Real.log N at hw
  rw [PrimeBand.primes,Nat.floor_natCast] at hw
  have hq : ((levelZ N ^ 2:ℕ):ℝ)^8 ≤ Real.sqrt N := ExplicitCertificates.level hn.le
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn.le
  have hz : levelZ N ≤ N := by
    by_cases h : 1 ≤ levelZ N
    · have h' : (1:ℝ) ≤ levelZ N := by exact_mod_cast h
      rw [Nat.cast_pow,← pow_mul] at hq
      have hle := (le_self_pow₀ h' (by decide : 2*8 ≠ 0)).trans hq
      exact_mod_cast hle.trans (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hn' (by decide)⟩)
    · omega
  intro S hs
  have hsub : S ⊆ N.primesLE := hs.trans (PrimeWindow.nested hz)
  have hgood : good S := fun _ hp => (Nat.mem_primesLE.mp (hsub hp)).2
  linarith only [euler hgood,w_subset hsub,hw,hl]

def missed (N k : ℕ) (D : Finset ℕ) :=
  D.filter (fun d => ¬∃ p ∈ window N k, p ∣ N-d)

theorem missed_eq (N k : ℕ) (D : Finset ℕ) :
    missed N k D = selected N (allowed N k) D := by
  ext d
  rw [missed,MaskCapacity.selected,Finset.mem_filter,Finset.mem_filter]
  refine and_congr_right (fun _ => ?_)
  constructor
  · exact fun h p hp hd => Classical.byContradiction fun hpb =>
      h ⟨p,Finset.mem_sdiff.mpr ⟨hp,hpb⟩,hd⟩
  · rintro h ⟨p,hp,hd⟩
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hp
    exact hn (h _ hs hd)

theorem gap_bound {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, 1 ≤ k → ∀ D A : Finset ℕ,
      Shape N D A → Tests C N D A →
      ((missed N k D).card:ℝ) ≤ constant C * costK k * scale N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [capacity hC,cost_bound,hg.eventually (eventually_ge_atTop 1)]
    with N hh hb hl
  intro he k hk D A hs ht
  rw [missed_eq]
  have h := hh he _ (good_allowed N k) subset_union_left D A hs ht
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb k hk)
    (constant_pos hC).le) (base_nonneg hl)).trans_eq ?_)
  rw [← base_scale]
  ring

end
end LogWindow

/-!
# A finite generating function for the prime divisors of the complements

Each candidate prime can be included independently with its own weight.
Only finite sums and products are used.
-/
namespace MaskAverage
open Finset Real Filter MaskedTarget PrimeFamilies EulerBounds
  MaskCapacity CharacterTransfer SwapAveraging OneSmall MarkedUniform
open scoped Classical
noncomputable section

def mass (f : ℕ → ℝ) (S T : Finset ℕ) :=
  (∏ p ∈ T, f p) * ∏ p ∈ S \ T, (1-f p)

def mixed (f : ℕ → ℝ) (S : Finset ℕ) :=
  ∏ p ∈ S, (f p * factor p + (1-f p))

def hits (N : ℕ) (S : Finset ℕ) (d : ℕ) := S.filter (fun p => p ∣ N-d)

theorem contain (f : ℕ → ℝ) {H S : Finset ℕ} (hh : H ⊆ S) :
    (∑ T ∈ S.powerset, if H ⊆ T then mass f S T else 0) = ∏ p ∈ H, f p := by
  let g := fun p => if p ∈ H then (0:ℝ) else 1-f p
  have hprod : (∏ p ∈ S, (f p + g p)) = ∏ p ∈ H, f p := by
    have h : S.filter (fun p => p ∈ H) = H := by ext i; simp; exact fun hi => hh hi
    calc
      _ = ∏ p ∈ S, if p ∈ H then f p else 1 := by
        refine prod_congr rfl (fun p _ => ?_)
        by_cases hp : p ∈ H <;> simp [g,hp]
      _ = _ := by rw [← prod_filter,h]
  rw [← hprod,prod_add]
  refine sum_congr rfl (fun T _ => ?_)
  by_cases h : H ⊆ T
  · rw [ite_eq_left h,mass]
    apply congrArg ((∏ p ∈ T, f p) * ·)
    exact prod_congr rfl (fun p hp => (ite_eq_right (fun hp' => (mem_sdiff.mp hp).2 (h hp'))).symm)
  · obtain ⟨p,hp,hn⟩ := not_subset.mp h
    rw [ite_eq_right h,prod_eq_zero (mem_sdiff.mpr ⟨hh hp,hn⟩) (show g p = 0 by simp [g,hp]),mul_zero]

theorem mean (f : ℕ → ℝ) (S : Finset ℕ) :
    (∑ T ∈ S.powerset, mass f S T * E T) = mixed f S := by
  rw [mixed,prod_add]
  refine sum_congr rfl (fun T _ => ?_)
  rw [prod_mul_distrib,mass,E]
  ring

theorem pass_iff {N d : ℕ} (B T : Finset ℕ) :
    passes N (levelZ N) d (B ∪ T) ↔ hits N (allSmall N \ B) d ⊆ T := by
  constructor
  · intro h p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    obtain ⟨hs,hb⟩ := mem_sdiff.mp hm
    exact (mem_union.mp (h p hs hd)).resolve_left hb
  · intro h p hp hd
    by_cases hb : p ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (h (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,hb⟩,hd⟩))

theorem charge (N : ℕ) (B D : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ D, ∏ p ∈ hits N (allSmall N \ B) d, f p) =
      ∑ T ∈ (allSmall N \ B).powerset,
        mass f (allSmall N \ B) T * ((MaskCapacity.selected N (B ∪ T) D).card:ℝ) := by
  let S := allSmall N \ B
  calc
    _ = ∑ d ∈ D, ∑ T ∈ S.powerset,
        if hits N S d ⊆ T then mass f S T else 0 := by
      refine sum_congr rfl (fun d _ => ?_)
      exact (contain f (filter_subset (fun p => p ∣ N-d) S)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun T _ => ?_)
      change (∑ d ∈ D, if hits N (allSmall N \ B) d ⊆ T then _ else _) = _
      simp_rw [← pass_iff B T]
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem generating {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B : Finset ℕ, good B → N.primeFactors ⊆ B →
      ∀ f : ℕ → ℝ, (∀ p ∈ allSmall N \ B, 0 ≤ f p ∧ f p ≤ 1) →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (∑ d ∈ D, ∏ p ∈ hits N (allSmall N \ B) d, f p) ≤
        (constant C * E B * base N) * mixed f (allSmall N \ B) := by
  filter_upwards [capacity hC] with N h
  intro he B hb hn f hf D A hs ht
  rw [charge,← mean,mul_sum]
  refine sum_le_sum (fun T hT => ?_)
  have hsub := mem_powerset.mp hT
  have ht' : good T := fun _ hp => (Nat.mem_primesLE.mp (mem_sdiff.mp (hsub hp)).1).2
  have hd : Disjoint B T := disjoint_left.mpr fun _ hp hp' => (mem_sdiff.mp (hsub hp')).2 hp
  have hu := h he _ (hb.union ht') (hn.trans subset_union_left) D A hs ht
  rw [E,prod_union hd] at hu
  have hm : 0 ≤ mass f (allSmall N \ B) T := mul_nonneg
    (prod_nonneg (fun p hp => (hf p (hsub hp)).1))
    (prod_nonneg (fun p hp => sub_nonneg.mpr (hf p (mem_sdiff.mp hp).1).2))
  refine (mul_le_mul_of_nonneg_left hu hm).trans_eq ?_
  unfold E
  ring

end
end MaskAverage

/-!
# Euler product estimate for the generating function
-/
namespace PrimeWeights
open Finset Filter Real PrimeFamilies EulerBounds MaskAverage
  LogWindow OneSmall
noncomputable section

def correction (n : ℕ) : ℝ := ((n:ℝ)-1)⁻¹ - (n:ℝ)⁻¹

theorem corr_pos {n : ℕ} (hn : 2 ≤ n) : 0 ≤ correction n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [correction,sub_nonneg,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem corr_bound {S : Finset ℕ} (hs : good S) : ∑ p ∈ S, correction p ≤ 1 := by
  let Y := PrimeFamilies.value S + 2
  have hy : 2 ≤ Y := by unfold Y; omega
  have h : S ⊆ Icc 2 Y := by
    intro p hp
    have hle := Nat.le_of_dvd hs.pos (dvd_prod_of_mem (fun i => i) hp)
    exact mem_Icc.mpr ⟨(hs _ hp).two_le,hle.trans (Nat.le_add_right _ _)⟩
  let u := fun n : ℕ => -((n:ℝ)-1)⁻¹
  have hx (n : ℕ) : correction n = u (n+1) - u n := by
    simp only [correction,u,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    ring
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ hp _ =>
    corr_pos (mem_Icc.mp hp).1)).trans ?_
  simp_rw [hx]
  rw [sum_Icc_sub hy]
  simp [u]
  norm_num

theorem one_prime {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * factor p + (1-t) ≤ Real.exp (Real.log (factor p) * t + correction p) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hh := Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans_le (factor_ge hp))
  have h₁ : 1 - (factor p)⁻¹ = (p:ℝ)⁻¹ := by
    unfold factor
    field_simp
    ring
  rw [h₁] at hh
  have h₂ : factor p = 1 + ((p:ℝ)-1)⁻¹ := by
    unfold factor
    field_simp
    ring
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h₃ := mul_le_mul_of_nonneg_right hh ht
  have h₄ := mul_le_of_le_one_left (corr_pos hp.two_le) ht'
  unfold correction at *
  rw [h₂] at h₃ ⊢
  linarith only [h₃,h₄]

theorem mixed_exp {S : Finset ℕ} (hs : good S) {f : ℕ → ℝ}
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    mixed f S ≤ Real.exp ((∑ p ∈ S, Real.log (factor p) * f p) + 1) := by
  calc
    _ ≤ ∏ p ∈ S, Real.exp (Real.log (factor p) * f p + correction p) := by
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp =>
        one_prime (hs _ hp) (hf p hp).1 (hf p hp).2)
      exact add_nonneg (mul_nonneg (hf p hp).1 (zero_le_one.trans (factor_ge (hs _ hp))))
        (sub_nonneg.mpr (hf p hp).2)
    _ ≤ _ := by
      rw [← Real.exp_sum,sum_add_distrib,Real.exp_le_exp]
      exact add_le_add le_rfl (corr_bound hs)

theorem uniform :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ allSmall N, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      mixed (fun _ => t) S ≤ (32*Real.exp 1) * Real.exp (Real.log (Real.log N)*t) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small_cost,hg.eventually (eventually_gt_atTop 0)] with N h hl
  intro S hs t ht ht'
  change 0 < Real.log N at hl
  have hb : good S := fun p hp => (Nat.mem_primesLE.mp (hs hp)).2
  have h₀ := Real.log_le_log (zero_lt_one.trans_le (MaskCapacity.E_ge hb)) (h S hs)
  have hlog : Real.log (E S) = ∑ p ∈ S, Real.log (factor p) :=
    Real.log_prod (fun _ hp => (zero_lt_one.trans_le (factor_ge (hb _ hp))).ne')
  rw [Real.log_mul (by norm_num) hl.ne',hlog] at h₀
  refine (mixed_exp hb (f:=fun _ => t) (fun _ _ => ⟨ht,ht'⟩)).trans ?_
  rw [← sum_mul,← Real.exp_log (by norm_num : (0:ℝ) < 32),← Real.exp_add,
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h₀ ht,
    mul_le_of_le_one_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 32)) ht']

end
end PrimeWeights

/-!
# Lower tail for the number of distinct prime factors in the interval
-/
namespace WindowTail
open Finset Real Filter PrimeFamilies EulerBounds MaskCapacity
  LogWindow MaskAverage OneSmall CharacterTransfer SwapAveraging MarkedUniform
  PairedAsymptotic
open scoped Classical
noncomputable section

def omega (N k d : ℕ) := (hits N (window N k) d).card
def few (N k : ℕ) (D : Finset ℕ) (t : ℝ) :=
  D.filter (fun d => (omega N k d:ℝ) ≤ t * Real.log (Real.log N))
def coeff (C : ℝ) (k : ℕ) := constant C * costK k * (32*Real.exp 1)
def rate (t : ℝ) := t - t * Real.log t

theorem coeff_pos {C : ℝ} (hC : 0 ≤ C) (k : ℕ) : 0 < coeff C k := by
  have := constant_pos hC
  unfold coeff costK
  positivity

theorem rate_lt {t : ℝ} (ht : 0 < t) (ht' : t < 1) : rate t < 1 := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht)
    (ne_of_gt (one_lt_inv₀ ht |>.mpr ht'))
  rw [Real.log_inv] at h
  have hh := mul_lt_mul_of_pos_left h ht
  rw [mul_sub,mul_inv_cancel₀ ht.ne'] at hh
  unfold rate
  linarith

theorem weighted {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (∑ d ∈ D, t ^ omega N k d) ≤ coeff C k * scale N * Real.exp (Real.log (Real.log N)*t) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [generating hC,LogWindow.cost_bound,PrimeWeights.uniform,
    hg.eventually (eventually_ge_atTop 1)] with N h hb hw hl
  intro he k hk t ht ht' D A hs hχ
  have hu := h he _ (good_allowed N k) subset_union_left (fun _ => t)
    (fun _ _ => ⟨ht,ht'⟩) D A hs hχ
  simp only [prod_const] at hu
  have h₀ := hw (window N k) sdiff_subset t ht ht'
  have hbase := base_nonneg hl
  have hconst := (constant_pos hC).le
  have hE := zero_le_one.trans (E_ge (good_allowed N k))
  refine hu.trans ?_
  have hm := mul_le_mul_of_nonneg_left h₀ (mul_nonneg (mul_nonneg hconst hE) hbase)
  refine hm.trans ?_
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb k hk) hconst) hbase
  refine (mul_le_mul_of_nonneg_right h' (by positivity :
    0 ≤ 32 * Real.exp 1 * Real.exp (Real.log (Real.log N)*t))).trans_eq ?_
  rw [← base_scale,coeff]
  ring

theorem markov {N k : ℕ} (D : Finset ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ((few N k D t).card:ℝ) * Real.exp (Real.log (Real.log N) * (t*Real.log t)) ≤
      ∑ d ∈ D, t ^ omega N k d := by
  have h (d : ℕ) (hd : d ∈ few N k D t) :
      Real.exp (Real.log (Real.log N) * (t*Real.log t)) ≤ t ^ omega N k d := by
    have hh := mul_le_mul_of_nonpos_right (mem_filter.mp hd).2 (Real.log_nonpos ht.le ht')
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_nat_mul,Real.exp_log ht] at he
    exact le_trans (le_of_eq (congrArg Real.exp (by ring))) he
  have hs : few N k D t ⊆ D := filter_subset _ _
  have hm := (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun d _ _ => pow_nonneg ht.le (omega N k d)))
  simpa only [sum_const,nsmul_eq_mul] using hm

theorem lower_tail {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((few N k D t).card:ℝ) ≤ coeff C k * scale N * (Real.log N) ^ (rate t) := by
  filter_upwards [weighted hC,eventually_gt_atTop 1] with N h hn
  intro he k hk t ht ht' D A hs hχ
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have h₀ := (markov (N:=N) (k:=k) D ht ht').trans (h he k hk t ht.le ht' D A hs hχ)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (Real.log (Real.log N) * (t * Real.log t)))
  refine h₀.trans_eq ?_
  rw [Real.rpow_def_of_pos hl,mul_assoc (coeff C k * scale N),← Real.exp_add]
  unfold rate
  ring_nf

theorem relative {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((few N k D t).card:ℝ) ≤ ε * ((N:ℝ) * Real.log (Real.log N) / (Real.log N)^2) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hδ := sub_pos.mpr (rate_lt ht ht')
  have hh : Tendsto (fun N : ℕ =>
      Real.log (Real.log N) / (Real.log N) ^ (1 - rate t)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 1 hδ).tendsto_div_nhds_zero.comp hg
  have hc := coeff_pos hC k
  filter_upwards [lower_tail hC,hg.eventually (eventually_ge_atTop 1),
    hh.eventually (gt_mem_nhds (div_pos hε hc))] with N h hl hr
  intro he D A hs hχ
  change 1 ≤ Real.log N at hl
  have hl' := zero_lt_one.trans_le hl
  have hl'' := Real.log_nonneg hl
  change Real.log (Real.log N) / (Real.log N) ^ (1 - rate t) < ε / coeff C k at hr
  have hs' := (lt_div_iff₀ hc).mp hr
  rw [Real.rpow_sub hl',Real.rpow_one] at hs'
  refine (h he k hk t ht ht'.le D A hs hχ).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hs'.le (show
    0 ≤ (N:ℝ)*Real.log (Real.log N)/(Real.log N)^2 by positivity))
  unfold scale
  field_simp

end
end WindowTail

/-!
# Removing residue classes with an unusually high share of the deletions
-/
namespace WindowIncidence
open Finset Real Filter PrimeFamilies EulerBounds MaskCapacity
  LogWindow MaskAverage OneSmall CharacterTransfer SwapAveraging MarkedUniform
  PairedAsymptotic DivisorMoments ReflectedCounts
open scoped Classical
noncomputable section

def number (m : ℕ) := (m.primeFactors.card:ℝ)
def budget (N : ℕ) (D : Finset ℕ) :=
  6 * Real.log (Real.log N) * D.card + 3 * (N:ℝ) / (Real.log N)^3
def heavy (N k : ℕ) (D : Finset ℕ) :=
  (window N k).filter fun p => budget N D < p * size N p D

theorem divisors {m : ℕ} (hm : 0 < m) :
    (2:ℝ) ^ m.primeFactors.card ≤ tau m := by
  have hg := good.factors m
  have h : m.primeFactors.powerset.card ≤ m.divisors.card := by
    apply card_le_card_of_injOn PrimeFamilies.value
    · intro s hs
      exact Nat.mem_divisors.mpr
        ⟨(value_dvd (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd m),hm.ne'⟩
    · intro a ha b hb he
      exact (hg.sub (mem_powerset.mp ha)).pf.symm.trans
        ((congrArg Nat.primeFactors he).trans (hg.sub (mem_powerset.mp hb)).pf)
  rw [card_powerset] at h
  unfold tau
  exact_mod_cast h

theorem log_count {m : ℕ} (hm : 0 < m) : (2:ℝ)/3 * number m ≤ Real.log (tau m) := by
  have h := Real.log_le_log (by positivity) (divisors hm)
  rw [Real.log_pow,mul_comm] at h
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9] :
    (2:ℝ)/3 ≤ Real.log 2) (Nat.cast_nonneg _)).trans h

theorem individual {m N : ℕ} (hm : 0 < m) (hl : 1 ≤ Real.log N) :
    number m ≤ 6 * Real.log (Real.log N) + (3:ℝ)/2 * (tau m/(Real.log N)^4) := by
  have hp := zero_lt_one.trans_le hl
  have hτ := lt_of_lt_of_le (by positivity) (divisors hm)
  have hw := Real.log_le_sub_one_of_pos (div_pos hτ (pow_pos hp 4))
  rw [Real.log_div hτ.ne' (pow_ne_zero _ hp.ne'),Real.log_pow] at hw
  norm_num at hw
  linarith only [hw,log_count hm]

theorem divisor_sum_bound {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    {D A : Finset ℕ} (hs : Shape N D A) :
    ∑ d ∈ D, tau (N-d) ≤ 2 * (N:ℝ) * Real.log N := by
  have hi : ∑ d ∈ D, tau (N-d) ≤ ∑ i ∈ Icc 1 N, tau i := by
    refine sum_le_sum_of_injOn (fun d => N-d) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => tau_pos _)
    · intro a ha b hb he
      have ha' := (hs.1 _ ha).2
      have hb' := (hs.1 _ hb).2
      change N-a = N-b at he
      omega
    · exact image_subset_iff.mpr (fun a ha => mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hs.1 _ ha).2,
        Nat.sub_le _ _⟩)
  have h := moment_bound 1 N hn
  norm_num at h
  linarith only [hi,h,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

theorem number_sum {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    {D A : Finset ℕ} (hs : Shape N D A) :
    ∑ d ∈ D, number (N-d) ≤ budget N D := by
  have hp := zero_lt_one.trans_le hl
  have h := sum_le_sum (s:=D) (fun d hd =>
    individual (Nat.sub_pos_of_lt (hs.1 d hd).2) hl)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Finset.sum_div] at h
  have hh := div_le_div_of_nonneg_right (divisor_sum_bound hn hl hs)
    (by positivity : 0 ≤ (Real.log N)^4)
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by norm_num :
    (0:ℝ) ≤ 3/2))).trans_eq ?_)
  unfold budget
  field_simp

theorem incidences {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    {D A S : Finset ℕ} (hs : Shape N D A) (hg : good S) :
    ∑ p ∈ S, size N p D ≤ budget N D := by
  have hh (p : ℕ) : size N p D =
      ∑ d ∈ D, if d % p = N % p then (1:ℝ) else 0 := by rw [sum_boole]; rfl
  simp_rw [hh]
  rw [sum_comm]
  refine (sum_le_sum (fun d hd => ?_)).trans (number_sum hn hl hs)
  rw [sum_boole,number]
  apply Nat.cast_le.mpr
  refine card_le_card (fun p hp => ?_)
  have hm : d < N := (hs.1 _ hd).2
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hg _ h₁,(Nat.modEq_iff_dvd' hm.le).mp h₂,
    (Nat.sub_pos_of_lt hm).ne'⟩

theorem heavy_good (N k : ℕ) (D : Finset ℕ) : good (heavy N k D) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2

theorem rare {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    {D A : Finset ℕ} (hs : Shape N D A) (k : ℕ) :
    ∑ p ∈ heavy N k D, (p:ℝ)⁻¹ ≤ 1 := by
  have h₀ := Real.log_nonneg hl
  have hp := zero_lt_one.trans_le hl
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hb : 0 < budget N D := by unfold budget; positivity
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sum,mul_one]
  refine (sum_le_sum (fun p h => ?_)).trans (incidences hn hl hs (heavy_good N k D))
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (heavy_good N k D _ h).pos
  rw [← div_eq_mul_inv,div_le_iff₀ hpp,mul_comm]
  exact (mem_filter.mp h).2.le

theorem excessive {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    {D A : Finset ℕ} (hs : Shape N D A) :
    ((D.filter (fun d => (Real.log N)^4 < tau (N-d))).card:ℝ) ≤ 2*(N:ℝ)/(Real.log N)^3 := by
  let V := D.filter (fun d => (Real.log N)^4 < tau (N-d))
  have hh : ∑ _d ∈ V, (Real.log N)^4 ≤ ∑ d ∈ V, tau (N-d) :=
    sum_le_sum (fun _ hd => (mem_filter.mp hd).2.le)
  rw [sum_const,nsmul_eq_mul] at hh
  have h := hh.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun d _ _ => tau_pos _)).trans (divisor_sum_bound hn hl hs))
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le hl) 4)
  refine h.trans_eq ?_
  have hp := zero_lt_one.trans_le hl
  field_simp

end
end WindowIncidence

/-!
# Exact U4 reduction after excluding concentrated classes and large divisor counts
-/
namespace WindowReduction
open Finset Real Filter PrimeFamilies EulerBounds MaskCapacity
  LogWindow MaskAverage OneSmall CharacterTransfer SwapAveraging MarkedUniform
  PairedAsymptotic DivisorMoments ReflectedCounts WindowIncidence FreeReduction
  SemiprimeReduction MarkedKernel
open scoped Classical
noncomputable section

def expanded (N k : ℕ) (D : Finset ℕ) := allowed N k ∪ heavy N k D
def excess (N : ℕ) (D : Finset ℕ) := D.filter fun d => (Real.log N)^4 < tau (N-d)
def rest (C K : ℝ) (k N : ℕ) (B D A : Finset ℕ) :=
  (remaining C K N B D A \ MaskCapacity.selected N (expanded N k D) D) \ excess N D

theorem heavy_cost {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    {D A : Finset ℕ} (hs : Shape N D A) (k : ℕ) :
    E (heavy N k D) ≤ Real.exp 2 := by
  let S := heavy N k D
  have h (p : ℕ) (hp : p ∈ S) : Real.log (factor p) ≤ 2 * (p:ℝ)⁻¹ := by
    have hpr := heavy_good N k D p hp
    have h₁ : 2 ≤ (p:ℝ) := by exact_mod_cast hpr.two_le
    have h₂ : 0 < (p:ℝ)-1 := by linarith
    refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (factor_ge hpr))).trans ?_
    unfold factor
    field_simp
    linarith
  have hp := zero_lt_one.trans_le (E_ge (heavy_good N k D))
  apply (Real.log_le_log_iff hp (Real.exp_pos 2)).mp
  rw [Real.log_exp,E,Real.log_prod (fun p h =>
    (zero_lt_one.trans_le (factor_ge (heavy_good N k D p h))).ne')]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by norm_num) (rare hn hl hs k)

theorem expanded_bound {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, 1 ≤ k → ∀ D A : Finset ℕ,
      Shape N D A → Tests C N D A →
      ((MaskCapacity.selected N (expanded N k D) D).card:ℝ) ≤
        constant C * costK k * Real.exp 2 * scale N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [capacity hC,LogWindow.cost_bound,eventually_ge_atTop 1,
    hg.eventually (eventually_ge_atTop 1)] with N h hu hn hl
  intro he k hk D A hs ht
  have h₁ : Disjoint (allowed N k) (heavy N k D) :=
    disjoint_left.mpr fun _ hp h' => (Finset.mem_sdiff.mp (mem_filter.mp h').1).2 hp
  have h₂ : E (expanded N k D) = E (allowed N k) * E (heavy N k D) := prod_union h₁
  have h₃ := h he _ ((good_allowed N k).union (heavy_good N k D))
    (subset_union_left.trans subset_union_left) D A hs ht
  have hh : E (expanded N k D) ≤ costK k * Real.log (Real.log N) * Real.exp 2 := by
    rw [h₂]
    exact mul_le_mul (hu k hk) (heavy_cost hn hl hs k)
      (zero_le_one.trans (E_ge (heavy_good N k D)))
      ((zero_le_one.trans (E_ge (good_allowed N k))).trans (hu k hk))
  refine h₃.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (constant_pos hC).le) (base_nonneg hl)).trans_eq ?_)
  rw [← base_scale]
  ring

theorem cost {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, 1 ≤ k → ∀ K : ℝ, ∀ B D A : Finset ℕ,
      Shape N D A → Tests C N D A →
      ((remaining C K N B D A).card:ℝ) ≤ ((rest C K k N B D A).card:ℝ) +
        (constant C * costK k * Real.exp 2 + 2) * scale N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [expanded_bound hC,eventually_ge_atTop 1,hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with N h hn hl hll
  intro he k hk K B D A hs ht
  change 1 ≤ Real.log (Real.log N) at hll
  let U := MaskCapacity.selected N (expanded N k D) D
  let V := excess N D
  have hu : remaining C K N B D A ⊆ rest C K k N B D A ∪ (U ∪ V) := by
    intro d hd
    by_cases h₁ : d ∈ U
    · exact mem_union_right _ (mem_union_left _ h₁)
    by_cases h₂ : d ∈ V
    · exact mem_union_right _ (mem_union_right _ h₂)
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hd,h₁⟩,h₂⟩)
  have hc := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hv : (V.card:ℝ) ≤ 2*scale N := by
    refine (excessive hn hl hs).trans ?_
    unfold scale
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hll)) (pow_nonneg (Real.log_natCast_nonneg _) _)
  rw [add_mul]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (h he k hk D A hs ht) hv))
  exact_mod_cast hc

def Claim (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧ ((rest C K k N B D A).card:ℝ) ≤ M * scale N

theorem exact_window {k : ℕ} (hk : 1 ≤ k) : Published ↔ Claim k := by
  rw [FreeReduction.exact_remaining]
  constructor
  · intro h C hC
    obtain ⟨K,M,hK,hM,h₁⟩ := h C hC
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [h₁] with N hN
    intro he D A hs ht
    obtain ⟨B,hb,hc,hu⟩ := hN he D A hs ht
    have hsub : rest C K k N B D A ⊆ remaining C K N B D A :=
      Finset.sdiff_subset.trans Finset.sdiff_subset
    exact ⟨B,hb,hc,(Nat.cast_le.mpr (card_le_card hsub)).trans hu⟩
  · intro h C hC
    obtain ⟨K,M,hK,hM,h₁⟩ := h C hC
    have := constant_pos hC
    have : 0 < costK k := by unfold costK; positivity
    refine ⟨K,M + (constant C * costK k * Real.exp 2 + 2),hK,by positivity,?_⟩
    filter_upwards [h₁,cost hC] with N hN hr
    intro he D A hs ht
    obtain ⟨B,hb,hc,hu⟩ := hN he D A hs ht
    refine ⟨B,hb,hc,?_⟩
    rw [add_mul]
    exact (hr he k hk K B D A hs ht).trans (add_le_add hu le_rfl)

end
end WindowReduction

/-!
# A witness in every remaining complement

The chosen prime must be in the middle interval, outside the overrepresented
classes. The simultaneous estimates from ReflectedCounts still apply.
-/
namespace WindowReduction
open Finset Real Filter MaskCapacity LogWindow MaskAverage OneSmall
  CharacterTransfer SwapAveraging MarkedUniform PairedAsymptotic DivisorMoments
  ReflectedCounts WindowIncidence FreeReduction SemiprimeReduction LocalCapacity
open scoped Classical
noncomputable section

theorem witness {C K : ℝ} {k N d : ℕ} {B D A : Finset ℕ}
    (hz : 1 ≤ levelZ N) (hq : levelZ N ^ 2 ≤ limit C N) (hs : Shape N D A)
    (hd : d ∈ rest C K k N B D A) :
    d ∈ Restorable.free N D A ∧ regular C N D A d ∧ levelZ N ^ 2 < N-d ∧
    tau (N-d) ≤ (Real.log N)^4 ∧ number (N-d) ≤ 6 * Real.log (Real.log N) ∧
    ∃ p ∈ window N k, p ∣ N-d ∧ p * size N p D ≤ budget N D ∧ rich C N D A p ∧
      ((∃ q ∈ allSmall N, q ≠ p ∧ q ∣ N-d ∧ p*q ∣ N-d ∧ p*q < N-d ∧ rich C N D A (p*q)) ∨
       (K < factor N ∧ p ∉ B ∧ (∀ q ∈ allSmall N, q ∣ N-d → q = p))) := by
  obtain ⟨h₀,htau⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨hold,hmask⟩ := Finset.mem_sdiff.mp h₀
  obtain ⟨hfree,hr,hlt,hns⟩ := structure_of_mem hold
  have hm := (Restorable.free_iff.mp hfree).1
  have hh := Nat.sub_pos_of_lt (hs.1 d hm).2
  have ht : tau (N-d) ≤ (Real.log N)^4 :=
    le_of_not_gt fun h => htau (mem_filter.mpr ⟨hm,h⟩)
  have hnum : number (N-d) ≤ 6 * Real.log (Real.log N) := by
    have hu := Real.log_le_log (lt_of_lt_of_le (by positivity) (divisors hh)) ht
    rw [Real.log_pow] at hu
    norm_num at hu
    linarith only [hu,log_count hh]
  refine ⟨hfree,hr,hlt,ht,hnum,?_⟩
  have hex : ∃ p ∈ allSmall N, p ∣ N-d ∧ p ∉ expanded N k D := by
    by_contra! h
    exact hmask (mem_filter.mpr ⟨hm,h⟩)
  obtain ⟨p,hp,hpd,hout⟩ := hex
  have hw : p ∈ window N k := Finset.mem_sdiff.mpr ⟨hp,
    fun h => hout (mem_union_left _ h)⟩
  have hb : p * size N p D ≤ budget N D := le_of_not_gt fun h =>
    hout (mem_union_right _ (mem_filter.mpr ⟨hw,h⟩))
  obtain ⟨hpz,hp'⟩ := Nat.mem_primesLE.mp hp
  have hpl := hpz.trans ((le_self_pow₀ hz (by decide : 2 ≠ 0)).trans hq)
  refine ⟨p,hw,hpd,hb,hr p (mem_Icc.mpr ⟨hp'.pos,hpl⟩) hpd,?_⟩
  by_cases h : ∀ q ∈ allSmall N, q ∣ N-d → q = p
  · have hE : K < factor N := lt_of_not_ge fun h' =>
      hns ⟨p,mem_insert_of_mem (by simpa [h'] using hp),h⟩
    have hn : p ∉ B := fun hpB =>
      hns ⟨p,mem_insert_of_mem (by simpa [not_le.mpr hE] using hpB),h⟩
    exact Or.inr ⟨hE,hn,h⟩
  · push Not at h
    obtain ⟨q,hq',hqd,hne⟩ := h
    obtain ⟨hqz,hpr⟩ := Nat.mem_primesLE.mp hq'
    have hcop : p.Coprime q := hp'.coprime_iff_not_dvd.mpr fun hdv =>
      hne ((hpr.eq_one_or_self_of_dvd _ hdv).resolve_left hp'.ne_one).symm
    have hm := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
    have hle := (Nat.mul_le_mul hpz hqz).trans_eq (sq _).symm
    exact Or.inl ⟨q,hq',hne,hqd,hm,hle.trans_lt hlt,
      hr _ (mem_Icc.mpr ⟨Nat.mul_pos hp'.pos hpr.pos,hle.trans hq⟩) hm⟩

theorem many_distinct {N k : ℕ} {D V : Finset ℕ} (hl : 1 ≤ Real.log N)
    (hh : ∀ d ∈ D, d < N)
    (hs : V ⊆ D) (S : Finset ℕ)
    (hv : ∀ d ∈ V, ∃ p ∈ S, p ∈ window N k ∧ p ∣ N-d ∧ p * size N p D ≤ budget N D) :
    (Real.log N)^k * V.card ≤ S.card * budget N D := by
  let T := S.filter fun p => p ∈ window N k ∧ p * size N p D ≤ budget N D
  have h : V ⊆ T.biUnion (fun p => atMod N p D) := by
    intro d hd
    obtain ⟨p,hp,hw,hpd,hb⟩ := hv d hd
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hw,hb⟩,(mem_at (hh _ (hs hd)).le).mpr
      ⟨hs hd,hpd⟩⟩
  have hcard : (V.card:ℝ) ≤ ∑ p ∈ T, size N p D := by
    unfold size
    exact_mod_cast (card_le_card h).trans card_biUnion_le
  have hL := Real.log_natCast_nonneg N
  have hb : 0 ≤ budget N D := by
    have := Real.log_nonneg hl
    unfold budget
    positivity
  refine (mul_le_mul_of_nonneg_left hcard (pow_nonneg hL _)).trans ?_
  rw [mul_sum]
  have hu (p : ℕ) (hp : p ∈ T) : (Real.log N)^k * size N p D ≤ budget N D := by
    obtain ⟨_,hw,hb'⟩ := mem_filter.mp hp
    have hpp : p ∈ (levelZ N).primesLE := (Finset.mem_sdiff.mp hw).1
    have hp' := (Nat.mem_primesLE.mp hpp).2
    have hgt : (Real.log N)^k < p := lt_of_not_ge fun hle =>
      (Finset.mem_sdiff.mp hw).2 (mem_union_right _ ((PrimeBand.mem_primes
        (pow_nonneg hL k)).mpr ⟨hle,hp'⟩))
    exact (mul_le_mul_of_nonneg_right hgt.le (Nat.cast_nonneg _)).trans hb'
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hb

end
end WindowReduction

/-!
# Either the U4 bound holds, or many distinct intermediate primes are needed

The second alternative is necessary for a large swap. It does not assert
that any such swap exists.
-/
namespace WindowSpread
open Finset Filter Real LogWindow OneSmall PairedAsymptotic MaskCapacity
  WindowIncidence WindowReduction FreeReduction CharacterTransfer
  ReflectedCounts SwapAveraging MarkedUniform
open scoped Classical
noncomputable section

def leftover (C : ℝ) (k N : ℕ) (D A : Finset ℕ) := rest C 1 k N ∅ D A
def primes (C : ℝ) (k N : ℕ) (D A : Finset ℕ) :=
  (window N k).filter fun p =>
    p * size N p D ≤ budget N D ∧ rich C N D A p ∧ ∃ d ∈ leftover C k N D A, p ∣ N-d

def loss (C R : ℝ) (k : ℕ) :=
  R + (6 + LocalCapacity.bound C) + (constant C * costK k * Real.exp 2 + 2)

theorem controls {C : ℝ} (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, 1 ≤ k →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        (D.card:ℝ) ≤ ((leftover C k N D A).card:ℝ) + loss C R k * scale N := by
  obtain ⟨R,hR,hr⟩ := ExplicitCertificates.active_estimate hC
  refine ⟨R,hR,?_⟩
  filter_upwards [hr,remainder_bound hC (le_refl 1),WindowReduction.cost hC]
    with N hact hrem hcost
  intro he k hk D A hs ht
  have ha := hact he D A hs ht
  have hb := hrem he ∅ (empty_subset _) (by simp [MarkedKernel.cost]) D A hs ht
  have hc := hcost he k hk 1 ∅ D A hs ht
  have hd : (Restorable.free N D A).card + (Restorable.active N D A).card = D.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hd' := congrArg Nat.cast (α:=ℕ) (β:=ℝ) hd
  rw [Nat.cast_add] at hd'
  unfold leftover loss
  linarith only [hd',ha,hb,hc]

theorem capture {C : ℝ} {N k : ℕ} {D A : Finset ℕ}
    (hl : 1 ≤ Real.log N) (hz : 1 ≤ levelZ N) (hq : levelZ N ^ 2 ≤ limit C N)
    (hs : Shape N D A) :
    (Real.log N)^k * (leftover C k N D A).card ≤ (primes C k N D A).card * budget N D := by
  have hw := fun d (hd : d ∈ leftover C k N D A) => witness hz hq hs hd
  refine many_distinct hl (fun _ h => (hs.1 _ h).2)
    (fun d hd => (Restorable.free_iff.mp (hw d hd).1).1) _ ?_
  intro d hd
  obtain ⟨_,_,_,_,_,p,hp,hpd,hb,hr,_⟩ := hw d hd
  exact ⟨p,mem_filter.mpr ⟨hp,hb,hr,d,hd,hpd⟩,hp,hpd,hb⟩

theorem dichotomy {C : ℝ} (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, 1 ≤ k →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (D.card:ℝ) ≤ 2 * loss C R k * scale N ∨
        ((D.card:ℝ) < 2 * (leftover C k N D A).card ∧
        (Real.log N)^k < 18 * Real.log (Real.log N) * (primes C k N D A).card) := by
  obtain ⟨R,hR,h⟩ := controls hC
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨R,hR,?_⟩
  filter_upwards [h,level_limit hC,hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with N hN hq hl hell
  intro he k hk D A hs ht
  change 1 ≤ Real.log N at hl
  change 1 ≤ Real.log (Real.log N) at hell
  by_cases hd : (D.card:ℝ) ≤ 2 * loss C R k * scale N
  · exact Or.inl hd
  have hbig := lt_of_not_ge hd
  have hsum := hN he k hk D A hs ht
  have hh : (D.card:ℝ) < 2 * (leftover C k N D A).card := by linarith only [hbig,hsum]
  refine Or.inr ⟨hh,?_⟩
  have hp : 1 ≤ 2 * loss C R k := by
    have hc := constant_pos hC
    have hb := LocalCapacity.positive hC
    have hk' : 0 < costK k := by unfold costK; positivity
    unfold loss
    linarith only [hR,hb,mul_pos (mul_pos hc hk') (Real.exp_pos 2)]
  have hscale := (le_mul_of_one_le_left (scale_nonneg N) hp).trans hbig.le
  have hD := lt_of_le_of_lt (mul_nonneg (zero_le_one.trans hp) (scale_nonneg N)) hbig
  have hlow : (N:ℝ) / (Real.log N)^3 ≤ (D.card:ℝ) := by
    refine le_trans ?_ hscale
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hell))
      (pow_nonneg (Real.log_natCast_nonneg _) _)
  have hb : budget N D ≤ 9 * Real.log (Real.log N) * D.card := by
    unfold budget
    rw [mul_div_assoc]
    linarith only [hlow,le_mul_of_one_le_left hD.le hell]
  have hi := (capture (C:=C) (k:=k) hl hq.1 hq.2 hs).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  have hc := mul_lt_mul_of_pos_left hh (pow_pos (zero_lt_one.trans_le hl) k)
  apply lt_of_mul_lt_mul_right _ hD.le
  linarith only [hc,hi]

end
end WindowSpread
