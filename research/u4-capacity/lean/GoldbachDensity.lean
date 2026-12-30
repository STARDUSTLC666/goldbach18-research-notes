import GoldbachCertificates

/-!
# A uniform tail estimate on arbitrary sets of targets
-/
namespace MeanFactor
open Finset PrimeFamilies TruncatedProducts EulerBounds
noncomputable section

theorem majorant {n Y : ℕ} (hn : n ∈ Icc 1 Y) :
    E n.primeFactors ≤ 2 * ∑ d ∈ Icc 1 Y, if d ∣ n then (d:ℝ)⁻¹ else 0 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have hg := good.factors n
  have ha := EulerBounds.compare hg h₁ (fun _ hp => Nat.le_of_mem_primeFactors hp)
  apply ha.trans
  rw [mul_comm,← sum_filter,H,prod_one_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : good s :=
    hg.sub (mem_powerset.mp hs)
  refine sum_le_sum_of_injOn value ?_ (image_subset_iff.mpr ?_) ?_ ?_
  · intro s hs t ht he
    exact (h s hs).pf.symm.trans ((congrArg Nat.primeFactors he).trans (h t ht).pf)
  · intro s hs
    have hd : value s ∣ n :=
      (value_dvd (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd n)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(h s hs).pos,(Nat.le_of_dvd h₁ hd).trans h₂⟩,hd⟩
  · intro s _
    simp only [value,Nat.cast_prod,recip,prod_inv_distrib,le_refl]
  · intro d _ _
    positivity

theorem multiples {S : Finset ℕ} {Y d : ℕ} (hS : S ⊆ Icc 1 Y) (hd : 1 ≤ d) :
    ((S.filter (fun n => d ∣ n)).card:ℝ) ≤ (Y:ℝ) / d := by
  apply le_trans _ (Nat.cast_div_le (m:=Y) (n:=d))
  apply Nat.cast_le.mpr
  have ha : (S.filter (fun n => d ∣ n)).card ≤ (Icc 1 (Y/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n h
      obtain ⟨hn,hm⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS hn)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hm) hd,Nat.div_le_div_right h₂⟩
    · intro n hn m hm he
      exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
        ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))
  simpa using ha

def step (T d : ℕ) := -((max T d:ℕ):ℝ)⁻¹

theorem contribution {T Y d : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Icc 1 Y) (hd : 1 ≤ d) :
    (∑ n ∈ S, if d ∣ n then (d:ℝ)⁻¹ else 0) ≤
      (if d ≤ T then (S.card:ℝ) * (d:ℝ)⁻¹ else 0) + 2 * Y * (step T (d+1) - step T d) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  by_cases h : d ≤ T
  · have h₁ : ((S.filter (fun n => d ∣ n)).card:ℝ) ≤ S.card :=
      Nat.cast_le.mpr (card_filter_le _ _)
    have h₃ : step T d ≤ step T (d+1) := by
      unfold step
      apply neg_le_neg
      rw [← one_div,← one_div]
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < max T d by omega)
      · exact_mod_cast (show max T d ≤ max T (d+1) by omega)
    simp only [h,ite_true]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h₃)))
  · simp only [h,ite_false,zero_add,step,max_eq_right (show T ≤ d by omega),
      max_eq_right (show T ≤ d+1 by omega),Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_right (multiples hS hd) (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans ?_
    have hh : (0:ℝ) < d := by linarith
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) Y]

theorem sparse {Y T : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 Y) (hy : 1 ≤ Y) (ht : 1 ≤ T) :
    (∑ n ∈ S, E n.primeFactors) ≤ 2 * (1 + Real.log T) * S.card + 4 * Y / T := by
  refine (sum_le_sum (fun n hn => majorant (hS hn))).trans ?_
  rw [← mul_sum,sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun d hd => contribution (T:=T) hS (mem_Icc.mp hd).1)) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,sum_Icc_sub hy]
  have hm : (Icc 1 Y).filter (fun d => d ≤ T) ⊆ Icc 1 T := fun d hd => by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,h₂⟩
  have hh : ∑ d ∈ Icc 1 Y with d ≤ T, (d:ℝ)⁻¹ ≤ 1 + Real.log T := by
    apply le_trans _ (harmonic_le_one_add_log T)
    rw [harmonic_sum]
    exact sum_le_sum_of_subset_of_nonneg hm (fun d _ _ => by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) S.card)
  have h₂ : step T (Y+1) - step T 1 ≤ (T:ℝ)⁻¹ := by
    rw [step,step,max_eq_left ht,sub_neg_eq_add]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  rw [div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) Y)]

end
end MeanFactor

/-!
# An upper bound on representations retaining the dependence on the target
-/
namespace UniformPairs
open Finset Real Filter PrimeFamilies TruncatedProducts EulerBounds SieveFamily
  SieveDiagonal ExplicitCertificates PeriodicSieve SwapAveraging PairedBound
noncomputable section

theorem interval {Q : ℕ} (k : Kernel Q) (R : ℕ) :
    ∑ n ∈ range R, k.weight n ≤ (R:ℝ) * k.energy + (Q:ℝ)^4 := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ∑ n ∈ range R, k.term q n ≤ (R:ℝ) * mean q (k.term q) + (Q:ℝ)*(Q:ℝ)^2 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
    exact (mean_bound h₁ (k.periodic q hq) (k.bound q hq) R).trans (by gcongr)
  unfold Kernel.weight
  rw [sum_comm]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Kernel.energy]
  simp
  ring

theorem base {N Q : ℕ} {k : Kernel Q} (hk : Majorizes N k) :
    ((representations N).card:ℝ) ≤ 2*(Q:ℝ) + (N*k.energy + (Q:ℝ)^4) := by
  have hmem (p : ℕ) (hp : p ∈ original N) : p.Prime ∧ p < N := by
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    exact ⟨hp',(mem_Ioo.mp hi).2⟩
  have hs : original N ⊆ range N := fun p hp => mem_range.mpr (hmem p hp).2
  apply le_trans _ (add_le_add le_rfl
    ((sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => k.positive p)).trans (interval k N)))

  let F := paired N (original N)
  let G := F.filter (fun d => Q < d ∧ Q < N-d)
  have hsml : F ⊆ Icc 1 Q ∪ (Icc 1 Q).image (fun d => N-d) ∪ G := by
    intro d hd
    obtain ⟨hm,hq⟩ := mem_filter.mp hd
    obtain ⟨hpr,hlt⟩ := hmem d hm
    by_cases hs₁ : Q < d
    · by_cases hs₂ : Q < N-d
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,hs₁,hs₂⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨N-d,
          mem_Icc.mpr ⟨hq.pos,le_of_not_gt hs₂⟩,by omega⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hpr.pos,le_of_not_gt hs₁⟩))
  have hsz : F.card ≤ 2*Q + G.card := by
    refine (card_le_card hsml).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [two_mul]
  have hg : G ⊆ original N := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hsum : (G.card:ℝ) ≤ ∑ d ∈ original N, k.weight d := by
    have hh : ∑ _d ∈ G, (1:ℝ) ≤ ∑ d ∈ G, k.weight d := by
      refine sum_le_sum (fun d hd => ?_)
      obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hd
      have hp := hmem d (hg hd)
      exact hk d hp.1 hp.2 (mem_filter.mp hm).2 h₁ h₂
    simpa using hh.trans (sum_le_sum_of_subset_of_nonneg hg (fun n _ _ => k.positive n))
  exact le_trans (by exact_mod_cast hsz : (F.card:ℝ) ≤ 2*(Q:ℝ)+G.card)
    (add_le_add le_rfl hsum)


theorem factor_one (N : ℕ) : 1 ≤ E N.primeFactors :=
  one_le_prod₀ (fun p hp => factor_ge (good.factors N p hp))

def rootCut (X : ℕ) := ⌊Real.exp (Real.log X / 144)⌋₊

open scoped Topology

theorem new_level :
    ∀ᶠ X : ℕ in atTop, ((((rootCut X ^ 16)^2:ℕ):ℝ)^4 * (Real.log X)^2 ≤ X) := by
  have ht : Tendsto (fun X : ℕ => (Real.log X)^2 / (X:ℝ)^((1:ℝ)/9)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/9)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0]
    with X h hx
  have hℓ := (div_le_one (by positivity : 0 < (X:ℝ)^((1:ℝ)/9))).mp (le_of_lt h)
  rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  have h₁ : (rootCut X:ℝ) ≤ Real.exp (Real.log X / 144) :=
    Nat.floor_le (Real.exp_pos _).le
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ (16*2*4)
  apply (mul_le_mul h₂ hℓ (sq_nonneg _) (by positivity)).trans_eq
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by positivity),← Real.exp_add,
    show (↑(16*2*4:ℕ):ℝ) * (Real.log X / 144) + Real.log X * (1/9) = Real.log X by
      norm_num
      ring,Real.exp_log (by positivity)]

theorem uniform_mass :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → ∀ he : Even N,
      ∃ (z : ℕ) (hz : 1 ≤ z), (((z^2:ℕ):ℝ)^4 * (Real.log X)^2 ≤ X) ∧
        ((coeffs he hz).kernel N).energy * (Real.log X)^2 ≤
          42050 * E N.primeFactors := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => Real.exp (Real.log N / 144)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ) < 144))
  have ht : Tendsto rootCut atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hw := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [new_level,hl.eventually (eventually_ge_atTop 20880),
    hx.eventually (eventually_ge_atTop 2),ht.eventually (eventually_gt_atTop 1),
    hw.eventually FactorLoss.logsum_le] with X hx₁ hL hX ht' hs
  intro N hn he
  change 20880 ≤ Real.log X at hL
  change FactorLoss.W (PrimeBand.primes (rootCut X)) ≤ 3 * Real.log (rootCut X) at hs
  rw [PrimeBand.primes,Nat.floor_natCast] at hs
  have h₁ := (PrimeBand.log_floor hX).1
  rw [Real.log_exp] at h₁
  change Real.log X / 144 - 1 ≤ Real.log (rootCut X) at h₁
  have h₂ : Real.log X ≤ 145 * Real.log (rootCut X) := by linarith
  have hz : 1 ≤ rootCut X ^ 16 := one_le_pow₀ ht'.le
  refine ⟨rootCut X ^ 16,hz,hx₁,?_⟩
  have hp := total_pos he hz
  have ha := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (lower ht'.le) 2
  have hb := (ha.trans (SieveMass.compare_prod he hn)).trans
    (mul_le_mul_of_nonneg_right (SieveMass.truncated he ht' hs)
      (zero_le_one.trans (factor_one N)))
  have hc := (diagonal he hz).bound
  rw [diagonal_mass] at hc
  apply le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith [pow_le_pow_left₀ (Real.log_natCast_nonneg _) h₂ 2]

theorem representation_upper :
    ∀ᶠ X : ℕ in atTop, ∀ N ∈ Icc 1 (2*X), Even N →
      ((representations N).card:ℝ) * (Real.log X)^2 ≤ 85000 * X * E N.primeFactors := by
  filter_upwards [uniform_mass] with X h
  intro N hm he
  obtain ⟨hn,hn'⟩ := mem_Icc.mp hm
  obtain ⟨z,hz,hq,hb⟩ := h N hn he
  have ha := base ((coeffs he hz).majorizes N)
  have h₁ : (1:ℝ) ≤ ((z^2:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ hz
  have h₂ := (le_self_pow₀ h₁ (by decide : 4 ≠ 0))
  have hh : (2 * ((z^2:ℕ):ℝ) + ((z^2:ℕ):ℝ)^4) * (Real.log X)^2 ≤ 3 * X := by
    have hq' : 2 * ((z^2:ℕ):ℝ) + ((z^2:ℕ):ℝ)^4 ≤ 3 * ((z^2:ℕ):ℝ)^4 := by linarith
    apply (mul_le_mul_of_nonneg_right hq' (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by norm_num)
  have hnX : (N:ℝ) ≤ 2*X := by exact_mod_cast hn'
  have hf := factor_one N
  have h₄ := mul_le_mul_of_nonneg_right hnX (zero_le_one.trans hf)
  have h₅ := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) X)
  have h₆ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) N)
  have h₇ := mul_le_mul_of_nonneg_right ha (sq_nonneg (Real.log X))
  linarith [Nat.cast_nonneg (α:=ℝ) X]

end
end UniformPairs

/-!
# A positive proportion of distinct even targets rule out a swap
-/
namespace ManyTargets
open Finset Real Filter UniformPairs EulerBounds PairedBound PairFrequency
open scoped Classical
noncomputable section

def odds (X : ℕ) := X.primesLE.erase 2
def evenCount (N : ℕ) := if Even N then (representations N).card else 0
def large (X : ℕ) := (Icc 1 (2*X)).filter
  (fun N => Even N ∧ (X:ℝ)/64 < ((representations N).card:ℝ) * (Real.log X)^2)
def barred (C : ℝ) (X : ℕ) :=
  (Icc 1 (2*X)).filter (fun N => Even N ∧ ¬ admissible C N)

theorem double_count (X : ℕ) :
    (odds X).card ^ 2 ≤ ∑ N ∈ Icc 1 (2*X), evenCount N := by
  let F := fun N => if Even N then representations N else (∅ : Finset ℕ)
  have he : ∀ N, evenCount N = (F N).card := by
    intro N
    unfold evenCount F
    split <;> simp
  simp_rw [he]
  rw [sq,← card_product,← card_sigma]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => (⟨t.1+t.2,t.1⟩ : (_ : ℕ) × ℕ))
  · rintro ⟨p,q⟩ ht
    obtain ⟨hp,hq⟩ := mem_product.mp ht
    obtain ⟨hpne,hpm⟩ := mem_erase.mp hp
    obtain ⟨hqne,hqm⟩ := mem_erase.mp hq
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp hpm
    obtain ⟨hq₁,hq₂⟩ := Nat.mem_primesLE.mp hqm
    have hp' : 1 < p := hp₂.one_lt
    have hq' : 1 < q := hq₂.one_lt
    have ha : Even (p+q) := (hp₂.odd_of_ne_two hpne).add_odd (hq₂.odd_of_ne_two hqne)
    change (⟨p+q,p⟩ : (_ : ℕ) × ℕ) ∈ _
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,?_⟩
    change p ∈ F (p+q)
    rw [show F (p+q) = representations (p+q) by simp [F,ha]]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp',by omega⟩,hp₂⟩,
      by simpa using hq₂⟩
  · rintro ⟨p,q⟩ _ ⟨r,s⟩ _ h
    have h₁ : p+q = r+s := congrArg Sigma.fst h
    have h₂ : p = r := congrArg (fun t : (_ : ℕ) × ℕ => t.2) h
    simp only [Prod.mk.injEq]
    exact ⟨h₂,by omega⟩

open scoped Topology

theorem prime_lower : ∀ᶠ X : ℕ in atTop,
    (9:ℝ)/10 * ((X:ℝ) / Real.log X) ≤ X.primesLE.card := by
  have hne : ∀ᶠ t : ℝ in atTop, t / Real.log t ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  have h' := h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h'.eventually (lt_mem_nhds (by norm_num : (9:ℝ)/10 < 1)),
    eventually_gt_atTop 1] with X hr hx
  have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  change (9:ℝ)/10 < (⌊(X:ℝ)⌋₊.primeCounting:ℝ) / ((X:ℝ) / Real.log X) at hr
  rw [Nat.floor_natCast] at hr
  rw [Nat.primesLE_card_eq_primeCounting]
  exact ((lt_div_iff₀ (by positivity)).mp hr).le

theorem lower_sum :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^2 / 2 ≤
      ∑ N ∈ Icc 1 (2*X), (evenCount N:ℝ) * (Real.log X)^2 := by
  filter_upwards [prime_lower,eventually_ge_atTop 400] with X hpi hx
  have hx' : (400:ℝ) ≤ X := by exact_mod_cast hx
  have hl := Real.log_pos (show (1:ℝ) < X by linarith)
  have hs : (X.primesLE.card:ℝ) ≤ (odds X).card + (1:ℝ) := by
    have hh : X.primesLE.card ≤ (odds X).card + 1 := by
      rw [odds,card_erase_of_mem (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩)]
      omega
    exact_mod_cast hh
  have hl' : Real.log X ≤ (X:ℝ)/10 := by
    have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < (X:ℝ)/20 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h₁
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 20 by norm_num)]
  rw [← mul_div_assoc] at hpi
  have hb := (div_le_iff₀ hl).mp (hpi.trans hs)
  have ha : (4:ℝ)/5 * X ≤ (odds X).card * Real.log X := by linarith
  have h₂ : ((odds X).card:ℝ)^2 ≤ ∑ N ∈ Icc 1 (2*X), (evenCount N:ℝ) := by
    exact_mod_cast double_count X
  rw [← sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  linarith [pow_le_pow_left₀ (by positivity) ha 2,sq_nonneg (X:ℝ)]

theorem upper_sum :
    ∀ᶠ X : ℕ in atTop, (∑ N ∈ Icc 1 (2*X), (evenCount N:ℝ) * (Real.log X)^2) ≤
      (2*X:ℝ) * ((X:ℝ)/64) + 85000 * X * (∑ N ∈ large X, E N.primeFactors) := by
  filter_upwards [representation_upper] with X h
  have ha (N : ℕ) (hn : N ∈ Icc 1 (2*X)) :
      (evenCount N:ℝ) * (Real.log X)^2 ≤ (X:ℝ)/64 + 85000 * X *
        (if Even N ∧ (X:ℝ)/64 < ((representations N).card:ℝ) * (Real.log X)^2
          then E N.primeFactors else 0) := by
    by_cases he : Even N
    · simp only [evenCount,he,ite_true,true_and]
      split
      · exact (h N hn he).trans (le_add_of_nonneg_left (by positivity))
      · rename_i h'
        simpa using le_of_not_gt h'
    · simp [evenCount,he]
      positivity
  refine (sum_le_sum ha).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_filter]
  simp [large]


theorem many_large :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/10^7 ≤ (large X).card := by
  filter_upwards [lower_sum,upper_sum,eventually_gt_atTop 0] with X hl hu hx
  have hs : large X ⊆ Icc 1 (2*X) := filter_subset _ _
  have h := MeanFactor.sparse hs (by omega) (by decide : 1 ≤ 100000000)
  have hlog : Real.log (100000000:ℝ) ≤ 24 := by
    have h₁ : Real.log 10 ≤ 3 := by
      apply (Real.log_le_iff_le_exp (by norm_num)).mpr
      have h₂ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
      rw [← Real.exp_nat_mul] at h₂
      norm_num at h₂
      linarith
    rw [show (100000000:ℝ) = 10^8 by norm_num,Real.log_pow]
    norm_num
    linarith
  push_cast at h
  have hh : (∑ N ∈ large X, E N.primeFactors) ≤
      50 * (large X).card + 8 * X / 100000000 := by
    linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) (large X).card)]
  have hx' : (0:ℝ) < X := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hh hx'.le
  apply le_of_mul_le_mul_left _ hx'
  linarith [sq_nonneg (X:ℝ)]

theorem exclude {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop, large X ⊆ barred C X := by
  filter_upwards [uniform_count ExplicitCertificates.certificates hC
    (by norm_num : 0 < (1:ℝ)/64),eventually_gt_atTop 1] with X h hx
  intro N hn
  obtain ⟨hm,he,hg⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hm,he,?_⟩
  intro ha
  have h' := h N (mem_Icc.mp hm).2
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  simp only [PairFrequency.count,ha,ite_true] at h'
  linarith [(le_div_iff₀ (sq_pos_of_pos hl)).mp h']

theorem positive_proportion {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)/10^7 ≤ (barred C X).card := by
  filter_upwards [many_large,exclude hC] with X hx hs
  exact hx.trans (Nat.cast_le.mpr (card_le_card hs))

end
end ManyTargets
