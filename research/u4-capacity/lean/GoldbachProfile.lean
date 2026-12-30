import GoldbachWindow

/-!
# Original U4, simultaneous matching of residues and reflected small prime powers

ProfileMatching.matching gives a bijection for a prescribed modulus with a small error.
ProfileFamily.simultaneous avoids repeated good edges across a family of moduli.
ProfileRows.row_bound controls exceptional deletions across the whole family.
ProfileReduction.dichotomy exhibits a dense graph if a swap is large.
ProfileReduction.exact_graph leaves ProfileReduction.Claim open.
-/

/-!
# A single label for all valuations of the reflected integer at small primes
-/
namespace ProfileDivisors
open Finset Real Filter PrimeFamilies DivisorMoments
open scoped ArithmeticFunction Classical
noncomputable section

def small (N : ℕ) := ⌊Real.exp (Real.log N / (576 * Real.log (Real.log N)))⌋₊
def level (N : ℕ) := ⌊Real.exp (Real.log N / 16)⌋₊
def universal (N : ℕ) := PrimeFamilies.value (small N).primesLE ^ N
def part (N x : ℕ) := (universal N).gcd x
def label (N q n : ℕ) := (n % q, part N (N-n))

theorem part_pos (N : ℕ) {x : ℕ} (h : 0 < x) : 0 < part N x :=
  Nat.gcd_pos_of_pos_right _ h

theorem part_dvd (N x : ℕ) : part N x ∣ x := Nat.gcd_dvd_right _ _

theorem supported {N x : ℕ} (hn : 1 ≤ N) :
    (part N x).primeFactors ⊆ (small N).primesLE := by
  have hg : good (small N).primesLE := fun _ h => (Nat.mem_primesLE.mp h).2
  have hp : universal N ≠ 0 := (pow_pos hg.pos N).ne'
  have ht := Nat.primeFactors_mono (Nat.gcd_dvd_left (universal N) x) hp
  rwa [universal,Nat.primeFactors_pow _ (show N ≠ 0 by omega),hg.pf] at ht

theorem detects {N x m : ℕ} (hx : 0 < x) (hl : x ≤ N)
    (hs : m.primeFactors ⊆ (small N).primesLE) :
    m ∣ part N x ↔ m ∣ x := by
  refine ⟨fun h => h.trans (part_dvd _ _),fun h => Nat.dvd_gcd ?_ h⟩
  have hm := Nat.le_of_dvd hx h
  have hpos : m ≠ 0 := by rintro rfl; simp at h; omega
  refine (Nat.dvd_prod_primeFactors_pow_self hpos).trans ?_
  exact (pow_dvd_pow_of_dvd (value_dvd hs) m).trans (pow_dvd_pow _ (hm.trans hl))

theorem same_divisors {N q d a : ℕ} (hd : d < N) (ha : a < N)
    (h : label N q d = label N q a) :
    d ≡ a [MOD q] ∧ ∀ m : ℕ, m.primeFactors ⊆ (small N).primesLE →
      (m ∣ N-d ↔ m ∣ N-a) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  refine ⟨h₁,fun m hm => ?_⟩
  rw [← detects (Nat.sub_pos_of_lt hd) (Nat.sub_le N d) hm,h₂,
    detects (Nat.sub_pos_of_lt ha) (Nat.sub_le N a) hm]

theorem level_power {N : ℕ} (hn : 1 ≤ N) :
    (level N:ℝ)^8 ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) _).trans_eq ?_
  rw [← Real.exp_nat_mul,show ((↑(8*2:ℕ)):ℝ) * (Real.log N / 16) = Real.log N by
    norm_num; ring,Real.exp_log (by positivity)]

theorem positives {N : ℕ} (hl : 1 ≤ Real.log (Real.log N)) :
    1 ≤ level N ∧ 1 ≤ small N := by
  have h := Real.log_natCast_nonneg N
  have h' := zero_le_one.trans hl
  constructor <;> apply Nat.le_floor <;> rw [Nat.cast_one,Real.one_le_exp_iff] <;> positivity

/-! The coefficients are defined for any bounded test on the joint labels. -/
def coef (f : ℕ × ℕ → ℝ) (r m : ℕ) :=
  ∑ u ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius u.1:ℝ) * f (r,u.2)

theorem inversion (f : ℕ × ℕ → ℝ) (r : ℕ) {n : ℕ} (h : 0 < n) :
    ∑ m ∈ n.divisors, coef f r m = f (r,n) :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=coef f r) (g:=fun n => f (r,n))).mpr (fun _ _ => rfl) n h

theorem coef_bound {f : ℕ × ℕ → ℝ} (hf : ∀ v, |f v| ≤ 1) (r m : ℕ) :
    |coef f r m| ≤ tau m := by
  rw [coef,Nat.sum_divisorsAntidiagonal (fun i j => (ArithmeticFunction.moebius i:ℝ) * f (r,j))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : ℕ) (_ : i ∈ m.divisors) : |(ArithmeticFunction.moebius i:ℝ) * f (r,m/i)| ≤ 1 := by
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius i:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=i))
    exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (hf _)
  simpa [tau] using sum_le_sum h

theorem tau_mono {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) : tau m ≤ tau n :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd))

theorem tau_le (m : ℕ) : tau m ≤ m := by
  have h : m.divisors ⊆ Icc 1 m := fun i hi => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hi,Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
      (Nat.mem_divisors.mp hi).1⟩
  exact Nat.cast_le.mpr (by simpa using card_le_card h)

end
end ProfileDivisors

/-!
# Bounding the exceptional large square-divisor contribution
-/
namespace ProfileSquares
open Finset Real Filter ProfileDivisors PrimeFamilies DivisorMoments
open scoped Classical
noncomputable section

def bad (T x : ℕ) := ∃ b : ℕ, T < b ∧ b^2 ∣ x

theorem squares {N T : ℕ} (hn : 1 ≤ N) (ht : 1 ≤ T) :
    (((Icc 1 N).filter (bad T)).card:ℝ) ≤ 2 * (N:ℝ) / T := by
  let U := fun b : ℕ => (Icc 1 N).filter (fun x => b^2 ∣ x)
  let s := MeanFactor.step T
  have hsub : (Icc 1 N).filter (bad T) ⊆ (Icc 1 N).biUnion
      (fun b => if T < b then U b else ∅) := by
    intro x hx
    obtain ⟨hx',b,hb,hd⟩ := mem_filter.mp hx
    have h := Nat.le_of_dvd (mem_Icc.mp hx').1 hd
    have hb' : 1 ≤ b := by omega
    have hl := (le_self_pow₀ hb' (by decide : 2 ≠ 0)).trans (h.trans (mem_Icc.mp hx').2)
    refine mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb',hl⟩,?_⟩
    rw [ite_eq_left hb]
    exact mem_filter.mpr ⟨hx',hd⟩
  have hcnt := (card_le_card hsub).trans card_biUnion_le
  have hb (b : ℕ) (hb : b ∈ Icc 1 N) :
      ((if T < b then U b else ∅).card:ℝ) ≤ 2 * N * (s (b+1) - s b) := by
    have hb' := (mem_Icc.mp hb).1
    have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb'
    by_cases h : T < b
    · rw [ite_eq_left h]
      apply le_trans (MeanFactor.multiples (Subset.refl _) (one_le_pow₀ hb' (n:=2)))
      simp only [s,MeanFactor.step,max_eq_right h.le,max_eq_right (show T ≤ b+1 by omega),
        Nat.cast_add,Nat.cast_one,Nat.cast_pow]
      have hp : 0 < (b:ℝ) := by linarith
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) N]
    · rw [ite_eq_right h,card_empty,Nat.cast_zero]
      have h₁ : s b ≤ s (b+1) := by
        unfold s MeanFactor.step
        apply neg_le_neg
        rw [← one_div,← one_div]
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < max T b by omega))
          (by exact_mod_cast (show max T b ≤ max T (b+1) by omega))
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h₁)
  refine le_trans ?_ ((sum_le_sum hb).trans ?_)
  · exact_mod_cast hcnt
  rw [← mul_sum,sum_Icc_sub hn,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold s MeanFactor.step
  rw [max_eq_left ht,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem asymptotics :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 1 ≤ Real.log N ∧ 1 ≤ Real.log (Real.log N) ∧
      2048 * Real.log (Real.log N) ≤ Real.log N ∧ 2 ≤ (Real.log N)^32 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp hg
  filter_upwards [eventually_ge_atTop 1,hg.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1),
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2048))] with N hn hl hll h'
  change 2 ≤ Real.log N at hl
  change Real.log (Real.log N) / Real.log N < 1/2048 at h'
  have h₀ : 1 ≤ Real.log N := by linarith
  have h₁ := (div_lt_iff₀ (zero_lt_one.trans_le h₀)).mp h'
  exact ⟨hn,h₀,hll,by linarith,hl.trans (le_self_pow₀ h₀ (by decide))⟩

theorem tiny {N x d : ℕ} (hn : 1 ≤ N) (hll : 1 ≤ Real.log (Real.log N))
    (hx : 0 < x) (ht : tau x ≤ (Real.log N)^12) (hd : d ∣ part N x) (hs : Squarefree d) :
    (d:ℝ) ≤ Real.exp (Real.log N / 32) := by
  have he : d.primeFactors ⊆ x.primeFactors :=
    Nat.primeFactors_mono (hd.trans (part_dvd N x)) hx.ne'
  have hl : 0 < Real.log N := lt_of_le_of_ne (Real.log_natCast_nonneg _) (by
    intro h; rw [← h,Real.log_zero] at hll; linarith)
  have hl' := zero_lt_one.trans_le hll
  have hw := Real.log_le_log (lt_of_lt_of_le (by positivity) (WindowIncidence.divisors hx)) ht
  rw [Real.log_pow] at hw
  norm_num at hw
  have hh := WindowIncidence.log_count hx
  unfold WindowIncidence.number at hh
  have hc : (d.primeFactors.card:ℝ) ≤ 18 * Real.log (Real.log N) := by
    linarith [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he)]
  have hsub := (Nat.primeFactors_mono hd (part_pos N hx).ne').trans (supported hn)
  have hdp : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  apply (Real.log_le_log_iff hdp (Real.exp_pos _)).mp
  have hval := TruncatedProducts.log_value (good.factors d)
  rw [value_pf hs] at hval
  rw [Real.log_exp,hval]
  have hb (p : ℕ) (hp : p ∈ d.primeFactors) :
      Real.log p ≤ Real.log N / (576 * Real.log (Real.log N)) := by
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (hsub hp)
    exact (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
      ((Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.exp_pos _).le))).trans_eq
        (Real.log_exp _)
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  field_simp
  ring

theorem large_part {N x : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hll : 1 ≤ Real.log (Real.log N)) (hsmall : 2048 * Real.log (Real.log N) ≤ Real.log N)
    (hx : 0 < x) (ht : tau x ≤ (Real.log N)^12) (h : level N < part N x) :
    bad ⌊(Real.log N)^32⌋₊ x := by
  obtain ⟨b,d,he,hs⟩ := exists_sq_mul_squarefree (part N x)
  have hb : b^2 ∣ part N x := he ▸ dvd_mul_right _ _
  have hd : d ∣ part N x := he ▸ dvd_mul_left _ _
  refine ⟨b,?_,hb.trans (part_dvd N x)⟩
  by_contra! hle
  have h₁ := (Nat.cast_le (α:=ℝ) |>.mpr hle).trans (Nat.floor_le (by positivity))
  have h₂ : ((Real.log N)^32)^2 ≤ Real.exp (Real.log N / 32) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_pow,Real.log_pow,Real.log_exp]
    norm_num
    linarith
  have h₃ := mul_le_mul ((pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2).trans h₂)
    (tiny hn hll hx ht hd hs) (Nat.cast_nonneg d) (Real.exp_pos _).le
  rw [← Real.exp_add,show Real.log N / 32 + Real.log N / 32 = Real.log N / 16 by ring,
    ← Nat.cast_pow,← Nat.cast_mul,he] at h₃
  exact (not_le.mpr h) (Nat.le_floor h₃)

end
end ProfileSquares

/-!
# A summable error for all tests of the label, uniform in the residue modulus
-/
namespace ProfileTail
open Finset Real Filter ProfileDivisors ProfileSquares DivisorMoments
open scoped Classical
noncomputable section

def tail (N x : ℕ) : ℝ := if level N < part N x then (tau x)^2 else 0

theorem nonneg (N x : ℕ) : 0 ≤ tail N x := by
  unfold tail
  split <;> positivity

theorem split_tail {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N)
    (hll : 1 ≤ Real.log (Real.log N)) (hsmall : 2048 * Real.log (Real.log N) ≤ Real.log N)
    (x : ℕ) (hx : x ∈ Icc 1 N) :
    tail N x ≤ tau x ^ 3 / (Real.log N)^12 +
      (if bad ⌊(Real.log N)^32⌋₊ x then (Real.log N)^24 else 0) := by
  have hp := zero_lt_one.trans_le hl
  have ht := tau_pos x
  have h₁ : 0 ≤ tau x ^ 3 / (Real.log N)^12 := by positivity
  have h₂ : 0 ≤ if bad ⌊(Real.log N)^32⌋₊ x then (Real.log N)^24 else 0 := by
    split <;> positivity
  rw [tail]
  split
  next h =>
    rcases le_or_gt (tau x) ((Real.log N)^12) with hle|hlt
    · have hb := large_part hn hl hll hsmall (mem_Icc.mp hx).1 hle h
      rw [ite_eq_left hb]
      exact le_add_of_nonneg_of_le h₁
        ((pow_le_pow_left₀ ht hle 2).trans_eq (pow_mul _ 12 2).symm)
    · apply le_add_of_le_of_nonneg _ h₂
      rw [le_div_iff₀ (by positivity),pow_succ (tau x) 2]
      exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)
  · exact add_nonneg h₁ h₂

theorem cubic {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    (∑ x ∈ Icc 1 N, tau x^3 / (Real.log N)^12) ≤ 128 * N / (Real.log N)^5 := by
  rw [← Finset.sum_div]
  have hp := zero_lt_one.trans_le hl
  have hh : ∑ x ∈ Icc 1 N, tau x^3 ≤ (N:ℝ) * (1 + Real.log N)^7 := moment_bound 3 N hn
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log N)
    (show 1+Real.log N ≤ 2*Real.log N by linarith) 7
  refine (div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left h₁
    (Nat.cast_nonneg _))) (by positivity : 0 ≤ (Real.log N)^12)).trans_eq ?_
  field_simp
  ring

theorem large_squares {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) (h₂ : 2 ≤ (Real.log N)^32) :
    (∑ x ∈ Icc 1 N, if bad ⌊(Real.log N)^32⌋₊ x then (Real.log N)^24 else 0) ≤
      4 * N / (Real.log N)^5 := by
  let T := ⌊(Real.log N)^32⌋₊
  have hT : 1 ≤ T := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hT' : (Real.log N)^32 / 2 ≤ (T:ℝ) := by
    have ht : (Real.log N)^32 < (T:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hp := zero_lt_one.trans_le hl
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hb := (squares hn hT).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hT')
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (Real.log N)^24)).trans ?_
  calc
    _ = 4 * (N:ℝ) / (Real.log N)^8 := by field_simp; norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide))

theorem total :
    ∀ᶠ N : ℕ in atTop, (∑ x ∈ Icc 1 N, tail N x) ≤ 132 * N / (Real.log N)^5 := by
  filter_upwards [asymptotics] with N h
  obtain ⟨hn,hl,hll,hsmall,h₂⟩ := h
  refine (sum_le_sum (split_tail hn hl hll hsmall)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add (cubic hn hl) (large_squares hn hl h₂)).trans_eq ?_
  ring

theorem reflected {N : ℕ} {U : Finset ℕ} (hu : ∀ u ∈ U, u < N) :
    (∑ u ∈ U, tail N (N-u)) ≤ ∑ x ∈ Icc 1 N, tail N x := by
  refine sum_le_sum_of_injOn (fun u => N-u) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => nonneg _ _)
  · intro u h v h' he
    have hu' := hu _ h
    have hv' := hu _ h'
    change N-u = N-v at he
    omega
  · exact image_subset_iff.mpr (fun u h =>
      mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hu u h),Nat.sub_le _ _⟩)

end
end ProfileTail

/-!
# Periodic approximation to an arbitrary bounded function of the pair of labels
-/
namespace ProfileExpansion
open Finset Real Filter ProfileDivisors DivisorMoments PeriodicSieve
  CharacterTransfer SwapAveraging SemiprimeReduction
open scoped Classical
noncomputable section

def term (N q : ℕ) (f : ℕ × ℕ → ℝ) (m n : ℕ) : ℝ :=
  if m ∣ universal N ∧ n ≡ N [MOD m] then coef f (n % q) m else 0

def approx (N q : ℕ) (f : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (level N), term N q f m n

theorem periodic (N q : ℕ) (f : ℕ × ℕ → ℝ) (m : ℕ) :
    PeriodicAt (q*m) (term N q f m) := by
  intro n k h
  have hq : n % q = k % q := h.of_dvd (dvd_mul_right _ _)
  have hm : n ≡ N [MOD m] ↔ k ≡ N [MOD m] := by
    have h' := h.of_dvd (dvd_mul_left m q)
    exact ⟨fun hh => h'.symm.trans hh,fun hh => h'.trans hh⟩
  simp only [term,hm,hq]

theorem bounded {f : ℕ × ℕ → ℝ} (hf : ∀ v, |f v| ≤ 1) (N q m n : ℕ) :
    |term N q f m n| ≤ (m:ℝ) := by
  unfold term
  split
  · exact (coef_bound hf _ _).trans (tau_le _)
  · simp

theorem short {N n : ℕ} (hn : n < N) (q : ℕ) (f : ℕ × ℕ → ℝ) :
    approx N q f n =
      ∑ m ∈ (part N (N-n)).divisors with m ≤ level N, coef f (n % q) m := by
  have hp := part_pos N (Nat.sub_pos_of_lt hn)
  have heq : (Icc 1 (level N)).filter (fun m => m ∣ universal N ∧ n ≡ N [MOD m]) =
      (part N (N-n)).divisors.filter (fun m => m ≤ level N) := by
    ext m
    rw [mem_filter,mem_filter,mem_Icc,Nat.modEq_iff_dvd' hn.le]
    constructor
    · rintro ⟨⟨_,hle⟩,hu,hd⟩
      exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hu hd,hp.ne'⟩,hle⟩
    · rintro ⟨hm,hle⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hm,hle⟩,Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hm)⟩
  rw [approx]
  unfold term
  rw [← sum_filter,heq]

theorem error {N n : ℕ} (hn : n < N) (q : ℕ) {f : ℕ × ℕ → ℝ} (hf : ∀ v, |f v| ≤ 1) :
    |f (label N q n) - approx N q f n| ≤ ProfileTail.tail N (N-n) := by
  let s := (part N (N-n)).divisors
  let t := s.filter (fun m => m ≤ level N)
  have hx := Nat.sub_pos_of_lt hn
  have hp := part_pos N hx
  have hsub : t ⊆ s := filter_subset _ _
  have hid := sum_sdiff hsub (f:=coef f (n % q))
  rw [short hn,label,← inversion f (n % q) hp,← eq_sub_iff_add_eq.mpr hid]
  rw [ProfileTail.tail]
  split
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have h (m : ℕ) (hm : m ∈ s \ t) : |coef f (n % q) m| ≤ tau (N-n) :=
      (coef_bound hf _ _).trans (tau_mono hx
        ((Nat.dvd_of_mem_divisors (mem_sdiff.mp hm).1).trans (part_dvd _ _)))
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul,sq]
    refine mul_le_mul_of_nonneg_right ?_ (tau_pos _)
    exact (Nat.cast_le.mpr (card_le_card (show s \ t ⊆ s from sdiff_subset))).trans
      (tau_mono hx (part_dvd _ _))
  next h =>
    have ht : s ⊆ t := fun m hm => mem_filter.mpr
      ⟨hm,(Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hm)).trans (not_lt.mp h)⟩
    rw [sdiff_eq_empty_iff_subset.mpr ht,sum_empty,abs_zero]

theorem total_error {N q : ℕ} {f : ℕ × ℕ → ℝ} (hf : ∀ v, |f v| ≤ 1)
    {U : Finset ℕ} (hu : ∀ u ∈ U, u < N) :
    |(∑ n ∈ U, f (label N q n)) - (∑ n ∈ U, approx N q f n)| ≤
      ∑ x ∈ Icc 1 N, ProfileTail.tail N x := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun n h => error (hu _ h) q hf)).trans (ProfileTail.reflected hu))

end
end ProfileExpansion

/-!
# Transfer of every event on the joint labels from D to balanced semiprimes in A
-/
namespace ProfileTransfer
open Finset Real Filter ProfileDivisors ProfileExpansion PeriodicSieve
  CharacterTransfer SwapAveraging SemiprimeReduction PairedAsymptotic
open scoped Classical
noncomputable section

def unitError (N : ℕ) := (N:ℝ) / (Real.log N)^5
def balanced (C : ℝ) (N : ℕ) (A : Finset ℕ) := core (C+1) N A

theorem short_transfer {C : ℝ} {N q : ℕ} {D A : Finset ℕ}
    (hs : Shape N D A) (ht : Tests C N D A) (hn : 1 ≤ N)
    (hq : 1 ≤ q) (hq' : q ≤ level N) {f : ℕ × ℕ → ℝ} (hf : ∀ v, |f v| ≤ 1) :
    (∑ d ∈ D, approx N q f d) - (∑ a ∈ A, approx N q f a) ≤
      (level N:ℝ)^4 * (tolerance C N + 1) := by
  let X := level N
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hq.trans hq'
  have hpos : 0 ≤ tolerance C N + 1 := by
    unfold tolerance
    have := Real.log_natCast_nonneg N
    positivity
  have h₀ : (X:ℝ)^2 ≤ Real.sqrt N :=
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 8)).trans (level_power hn)
  have h (m : ℕ) (hm : m ∈ Icc 1 (level N)) :
      (∑ d ∈ D, term N q f m d) - (∑ a ∈ A, term N q f m a) ≤
        (X:ℝ)^2 * ((tolerance C N + 1) * X) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    have h₃ : ((q*m:ℕ):ℝ) ≤ (X:ℝ)^2 := by
      rw [sq,← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.mul_le_mul hq' h₂)
    refine (component_transfer hs ht (Nat.mul_pos hq h₁) (h₃.trans h₀)
      (periodic N q f m) (bounded hf N q m)).trans ?_
    exact mul_le_mul h₃ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) hpos)
      (mul_nonneg hpos (Nat.cast_nonneg _)) (sq_nonneg _)
  unfold approx
  rw [sum_comm,sum_comm (s:=A),← sum_sub_distrib]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  unfold X
  ring

theorem payment {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (level N:ℝ)^4 * (tolerance C N + 1) ≤ 2 * unitError N ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((A \ balanced C N A).card:ℝ) ≤ 2 * unitError N := by
  filter_upwards [ProfileSquares.asymptotics,scale_bound (C+1)] with N h hb
  obtain ⟨hn,hl,_⟩ := h
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hu : 0 ≤ C+1 := by positivity
  have hp := zero_lt_one.trans_le hl
  have htol : 0 ≤ tolerance C N + 1 := by unfold tolerance; positivity
  have hcut := wide_cut hu hl (level_power hn) hb
  have he : lower (C+1) N = lower C N / Real.log N := by
    unfold lower smoothScale
    rw [Real.rpow_add hp,Real.rpow_one]
    ring
  have h₁ : lower (C+1) N * (tolerance C N + 1) ≤ 2 * unitError N := by
    rw [he,div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right (price hC hl hn').2 hp.le).trans_eq ?_
    unfold unitError
    field_simp
  refine ⟨(mul_le_mul_of_nonneg_right hcut htol).trans h₁,?_⟩
  intro D A hs ht
  exact (WeightedCore.outside hs ht (price hu hl hn').1 hl hb).trans h₁

theorem transfer {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A → ∀ f : ℕ × ℕ → ℝ, (∀ v, |f v| ≤ 1) →
    (∑ d ∈ D, f (label N q d)) - (∑ a ∈ A, f (label N q a)) ≤ 266 * unitError N := by
  filter_upwards [eventually_ge_atTop 1,ProfileTail.total,payment hC] with N hn hu hp
  intro q hq hl D A hs ht f hf
  have hd := (total_error (q:=q) hf (U:=D) (fun _ hm => (hs.1 _ hm).2)).trans hu
  have ha := (total_error (q:=q) hf (U:=A) (fun _ hm => (hs.2.1 _ hm).2.1)).trans hu
  have h₁ := (short_transfer hs ht hn hq hl hf).trans hp.1
  have h₂ : 132 * (N:ℝ) / (Real.log N)^5 = 132 * unitError N := by unfold unitError; ring
  rw [h₂] at hd ha
  linarith only [(abs_le.mp hd).2,(abs_le.mp ha).1,h₁]

def cell (N q : ℕ) (T : Finset (ℕ × ℕ)) (U : Finset ℕ) := U.filter (fun n => label N q n ∈ T)

theorem events {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A → ∀ T : Finset (ℕ × ℕ),
      ((cell N q T D).card:ℝ) ≤ (cell N q T (balanced C N A)).card + 268 * unitError N := by
  filter_upwards [transfer hC,payment hC] with N h hp
  intro q hq hl D A hs ht T
  have hu := h q hq hl D A hs ht (fun v => if v ∈ T then 1 else 0)
    (by intro v; split <;> simp)
  simp only [sum_boole] at hu
  have hsub : cell N q T A ⊆ cell N q T (balanced C N A) ∪ (A \ balanced C N A) := by
    intro a ha
    obtain ⟨ham,hat⟩ := mem_filter.mp ha
    by_cases h' : a ∈ balanced C N A
    · exact mem_union_left _ (mem_filter.mpr ⟨h',hat⟩)
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨ham,h'⟩)
  have hh : ((cell N q T A).card:ℝ) ≤ (cell N q T (balanced C N A)).card +
      ((A \ balanced C N A).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  unfold cell at hh ⊢
  linarith only [hu,hh,hp.2 D A hs ht]

end
end ProfileTransfer

/-!
# Deficient Hall matching for a prescribed modulus, followed by completion
-/
namespace ProfileMatching
open Finset Filter ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer
open scoped Classical
noncomputable section

theorem rounded {m n : ℕ} {b : ℝ} (h : (m:ℝ) ≤ n + b) :
    m ≤ n + ⌊b⌋₊ := by
  by_cases h' : m ≤ n
  · omega
  have hr : m - n ≤ ⌊b⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_sub (by omega : n ≤ m)]
    linarith
  omega

theorem hall {N q : ℕ} {D U : Finset ℕ} {b : ℝ}
    (hu : ∀ a ∈ U, a < N) (hb : 0 ≤ b)
    (he : ∀ T : Finset (ℕ × ℕ), ((cell N q T D).card:ℝ) ≤ (cell N q T U).card + b) :
    ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ b ∧ ∃ g : ℕ → ℕ, Set.InjOn g (V : Set ℕ) ∧
      ∀ d ∈ V, g d ∈ U ∧ label N q d = label N q (g d) := by
  let P := Ico N (N + ⌊b⌋₊)
  have hp : P.card = ⌊b⌋₊ := by simp [P]
  let family (d : ↥D) := (U.filter fun a => label N q d = label N q a) ∪ P
  have enough (s : Finset ↥D) : s.card ≤ (s.biUnion family).card := by
    rcases eq_empty_or_nonempty s with rfl|⟨d₀,hd₀⟩
    · simp
    let T := s.image (fun d : ↥D => label N q d)
    have hi : s.card ≤ (cell N q T D).card := by
      apply card_le_card_of_injOn (fun d : ↥D => d.val)
      · intro d hd
        exact mem_filter.mpr ⟨d.property,mem_image_of_mem (fun d : ↥D => label N q d) hd⟩
      · exact Subtype.val_injective.injOn
    have hdis : Disjoint (cell N q T U) P := by
      refine disjoint_left.mpr (fun a ha ha' => ?_)
      exact (hu a (mem_filter.mp ha).1).not_ge (mem_Ico.mp ha').1
    have hsub : cell N q T U ∪ P ⊆ s.biUnion family := by
      intro a ha
      rcases mem_union.mp ha with h|h
      · obtain ⟨haU,hT⟩ := mem_filter.mp h
        obtain ⟨d,hd,heq⟩ := mem_image.mp hT
        exact mem_biUnion.mpr ⟨d,hd,mem_union_left _ (mem_filter.mpr ⟨haU,heq⟩)⟩
      · exact mem_biUnion.mpr ⟨d₀,hd₀,mem_union_right _ h⟩
    refine (hi.trans (rounded (he T))).trans ?_
    simpa only [card_union_of_disjoint hdis,hp] using card_le_card hsub
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective family).mp enough
  let g (d : ℕ) := if hd : d ∈ D then f ⟨d,hd⟩ else 0
  have hg : Set.InjOn g (D : Set ℕ) := by
    intro x hx y hy heq
    change x ∈ D at hx
    change y ∈ D at hy
    simp only [g,dite_eq_left hx,dite_eq_left hy] at heq
    exact congrArg Subtype.val (hf heq)
  have hm (d : ℕ) (hd : d ∈ D) : (g d ∈ U ∧ label N q d = label N q (g d)) ∨ g d ∈ P := by
    simpa only [family,mem_union,mem_filter,g,dite_eq_left hd] using hmem ⟨d,hd⟩
  let V := D.filter (fun d => g d < N)
  have hv : V ⊆ D := filter_subset _ _
  refine ⟨V,hv,?_,g,hg.mono (by exact_mod_cast hv),?_⟩
  · have hi : (D \ V).card ≤ P.card := by
      apply card_le_card_of_injOn g _ (hg.mono (fun _ h => (Finset.mem_sdiff.mp h).1))
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := Finset.mem_sdiff.mp hd
      exact (hm d hd₁).resolve_left (fun h => hd₂ (mem_filter.mpr ⟨hd₁,hu _ h.1⟩))
    rw [hp] at hi
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le hb)
  · intro d hd
    obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
    exact (hm d hd₁).resolve_right (fun h => hd₂.not_ge (mem_Ico.mp h).1)

theorem complete {D V A : Finset ℕ} {g : ℕ → ℕ} (he : D.card = A.card) (hv : V ⊆ D)
    (hi : Set.InjOn g (V : Set ℕ)) (hmap : ∀ d ∈ V, g d ∈ A) :
    ∃ f : ℕ → ℕ, Set.BijOn f (D : Set ℕ) (A : Set ℕ) ∧ ∀ d ∈ V, f d = g d := by
  have hsub : V.image g ⊆ A := image_subset_iff.mpr hmap
  have hc : Fintype.card ↥(D \ V) = Fintype.card ↥(A \ V.image g) := by
    simp only [Fintype.card_coe,card_sdiff_of_subset hv,card_sdiff_of_subset hsub,
      card_image_of_injOn hi,he]
  let e := Fintype.equivOfCardEq hc
  let f (d : ℕ) := if h : d ∈ D \ V then (e ⟨d,h⟩).val else g d
  have hf (d : ℕ) (hd : d ∈ V) : f d = g d := dite_eq_right (fun h => (Finset.mem_sdiff.mp h).2 hd)
  refine ⟨f,(image_eq_iff_bijOn_of_card he.le).mp ?_,hf⟩
  ext a
  constructor
  · intro ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    by_cases h : d ∈ V
    · rw [hf _ h]
      exact hmap _ h
    · have hh := Finset.mem_sdiff.mpr ⟨hd,h⟩
      rw [show f d = _ from dite_eq_left hh]
      exact (Finset.mem_sdiff.mp (e ⟨d,hh⟩).property).1
  · intro ha
    by_cases h : a ∈ V.image g
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨d,hv hd,hf _ hd⟩
    · obtain ⟨⟨d,hd⟩,heq⟩ := e.surjective ⟨a,Finset.mem_sdiff.mpr ⟨ha,h⟩⟩
      exact mem_image.mpr ⟨d,(Finset.mem_sdiff.mp hd).1,(dite_eq_left hd).trans (congrArg Subtype.val heq)⟩

theorem matching {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A →
      ∃ f : ℕ → ℕ, Set.BijOn f (D : Set ℕ) (A : Set ℕ) ∧
        ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ 268 * unitError N ∧
        ∀ d ∈ V, f d ∈ balanced C N A ∧ label N q d = label N q (f d) := by
  filter_upwards [events hC] with N he
  intro q hq hl D A hs ht
  have hsub (a : ℕ) (ha : a ∈ balanced C N A) : a ∈ A :=
    (SemiprimeReduction.mem_core.mp ha).1
  have hn : 0 ≤ 268 * unitError N := by
    unfold unitError
    have := Real.log_natCast_nonneg N
    positivity
  obtain ⟨V,hv,hb,g,hg,hm⟩ := hall (fun a h => (hs.2.1 a (hsub a h)).2.1) hn (he q hq hl D A hs ht)
  obtain ⟨f,hf,hfg⟩ := complete hs.2.2.1 hv hg (fun d h => hsub _ (hm d h).1)
  refine ⟨f,hf,V,hv,hb,fun d h => ?_⟩
  rw [hfg d h]
  exact hm d h

end
end ProfileMatching

/-!
# Joint counts and the sum of their absolute discrepancies
-/
namespace ProfileVariation
open Finset Filter Real ProfileDivisors ProfileTransfer CharacterTransfer SwapAveraging
open scoped Classical
noncomputable section

def countAt (N q : ℕ) (U : Finset ℕ) (v : ℕ × ℕ) : ℝ :=
  ((U.filter fun n => label N q n = v).card:ℝ)

theorem count_sum (N q : ℕ) (U : Finset ℕ) (T : Finset (ℕ × ℕ)) :
    ∑ v ∈ T, countAt N q U v = ((cell N q T U).card:ℝ) := by
  unfold countAt cell
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

theorem weighted (N q : ℕ) (U : Finset ℕ) (T : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) :
    ∑ n ∈ U, ∑ v ∈ T, (if label N q n = v then w v else 0) =
    ∑ v ∈ T, countAt N q U v * w v := by
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul,countAt]

theorem truncate {f : ℕ × ℕ → ℝ} (hf : ∀ v, |f v| ≤ 1) (C : ℝ) (N q : ℕ) (A : Finset ℕ) :
    (∑ a ∈ A, f (label N q a)) - (∑ a ∈ balanced C N A, f (label N q a)) ≤
    ((A \ balanced C N A).card:ℝ) := by
  have hs : balanced C N A ⊆ A := fun _ h => (SemiprimeReduction.mem_core.mp h).1
  rw [← sum_sdiff_eq_sub hs]
  simpa using sum_le_sum (s:=A \ balanced C N A)
    (fun a _ => (le_abs_self (f (label N q a))).trans (hf _))

theorem variation {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A → ∀ T : Finset (ℕ × ℕ),
      (∑ v ∈ T, |countAt N q D v - countAt N q (balanced C N A) v|) ≤ 268 * unitError N := by
  filter_upwards [transfer hC,payment hC] with N h hp
  intro q hq hl D A hs ht T
  let z (v : ℕ × ℕ) := countAt N q D v - countAt N q (balanced C N A) v
  let w (v : ℕ × ℕ) : ℝ := if 0 ≤ z v then 1 else -1
  let f (u : ℕ × ℕ) := ∑ v ∈ T, if u = v then w v else 0
  have hf (u : ℕ × ℕ) : |f u| ≤ 1 := by
    rw [show f u = _ from sum_ite_eq T u w]
    unfold w
    split_ifs <;> simp
  have hu := h q hq hl D A hs ht f hf
  have hv := (truncate hf C N q A).trans (hp.2 D A hs ht)
  have hh : (∑ d ∈ D, f (label N q d)) - (∑ a ∈ balanced C N A, f (label N q a)) ≤
      268 * unitError N := by linarith only [hu,hv]
  unfold f at hh
  rw [weighted,weighted,← sum_sub_distrib] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro v _
  rw [← sub_mul]
  change |z v| = z v * w v
  unfold w
  split
  · rename_i hpos
    rw [abs_of_nonneg hpos,mul_one]
  · rename_i hneg
    rw [abs_of_neg (lt_of_not_ge hneg),mul_neg_one]

def labelSet (N q : ℕ) := range q ×ˢ Icc 1 N
def threshold (N q : ℕ) (v : ℕ × ℕ) := unitError N / (q:ℝ) * (v.2:ℝ)⁻¹

theorem in_labelSet {N q d : ℕ} (hq : 1 ≤ q) (hd : d < N) : label N q d ∈ labelSet N q := by
  have hx := Nat.sub_pos_of_lt hd
  exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),mem_Icc.mpr
    ⟨part_pos _ hx,(Nat.le_of_dvd hx (part_dvd _ _)).trans (Nat.sub_le _ _)⟩⟩

theorem total_threshold {N q : ℕ} (hl : 1 ≤ Real.log N) (hq : 1 ≤ q) :
    (∑ v ∈ labelSet N q, threshold N q v) ≤ 2 * Real.log N * unitError N := by
  have hq' : (0:ℝ) < q := by positivity
  have he : 0 ≤ unitError N := by unfold unitError; positivity
  unfold labelSet threshold
  rw [sum_product]
  simp only [← mul_sum,sum_const,card_range,nsmul_eq_mul,← EulerBounds.harmonic_sum]
  have hh : (harmonic N:ℝ) ≤ 2 * Real.log N := by linarith [harmonic_le_one_add_log N]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh he)
  field_simp

end
end ProfileVariation

/-!
# Except for a smaller error, each matched deletion has many choices in its own class
-/
namespace ProfileTypical
open Finset Filter Real ProfileDivisors ProfileTransfer ProfileVariation
  CharacterTransfer SwapAveraging DivisorMoments
open scoped Classical
noncomputable section

def plenty (C : ℝ) (N q : ℕ) (D A : Finset ℕ) (v : ℕ × ℕ) : Prop :=
  threshold N q v ≤ countAt N q D v ∧ threshold N q v ≤ countAt N q (balanced C N A) v ∧
  Real.log N * |countAt N q D v - countAt N q (balanced C N A) v| ≤ countAt N q D v

def sparse (C : ℝ) (N q : ℕ) (D A : Finset ℕ) :=
  cell N q ((labelSet N q).filter fun v => ¬plenty C N q D A v) D

def long (N : ℕ) (D : Finset ℕ) := D.filter fun d => level N < part N (N-d)

theorem charge {x y t L : ℝ} (hl : 1 ≤ L) (ht : 0 ≤ t)
    (h : ¬(t ≤ x ∧ t ≤ y ∧ L * |x-y| ≤ x)) : x ≤ t + L * |x-y| := by
  have ha : |x-y| ≤ L * |x-y| := le_mul_of_one_le_left (abs_nonneg _) hl
  by_contra! he
  exact h ⟨by linarith [abs_nonneg (x-y)],by linarith [le_abs_self (x-y)],by linarith⟩

theorem sparse_bound {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A →
    ((sparse C N q D A).card:ℝ) ≤ 270 * Real.log N * unitError N := by
  filter_upwards [variation hC,ProfileSquares.asymptotics] with N hv hn
  intro q hq hq' D A hs ht
  have hl := hn.2.1
  let T := (labelSet N q).filter fun v => ¬plenty C N q D A v
  have hp (v : ℕ × ℕ) : 0 ≤ threshold N q v := by unfold threshold unitError; positivity
  have h₁ := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun v => ¬plenty C N q D A v)
    (labelSet N q)) (fun v _ _ => hp v)).trans (total_threshold hl hq)
  have h₂ := mul_le_mul_of_nonneg_left (hv q hq hq' D A hs ht T) (zero_le_one.trans hl)
  have hc (v : ℕ × ℕ) (hv : v ∈ T) :
      countAt N q D v ≤ threshold N q v + Real.log N *
        |countAt N q D v - countAt N q (balanced C N A) v| :=
    charge hl (hp v) (mem_filter.mp hv).2
  have hu := sum_le_sum hc
  rw [count_sum,sum_add_distrib,← mul_sum] at hu
  change ((cell N q T D).card:ℝ) ≤ _
  change (∑ v ∈ T, threshold N q v) ≤ _ at h₁
  linarith only [hu,h₁,h₂]

theorem long_bound :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, (∀ d ∈ D, d < N) →
      ((long N D).card:ℝ) ≤ 132 * unitError N := by
  filter_upwards [ProfileTail.total] with N h
  intro D hD
  have hr := (ProfileTail.reflected (N:=N) (U:=long N D)
    (fun d hd => hD d (mem_filter.mp hd).1)).trans h
  have h₀ (d : ℕ) (hd : d ∈ long N D) : (1:ℝ) ≤ ProfileTail.tail N (N-d) := by
    obtain ⟨hd',hh⟩ := mem_filter.mp hd
    have ht : (1:ℝ) ≤ tau (N-d) := by
      have hpos : 1 ≤ (N-d).divisors.card := card_pos.mpr
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(Nat.sub_pos_of_lt (hD _ hd')).ne'⟩⟩
      unfold tau
      exact_mod_cast hpos
    rw [ProfileTail.tail,ite_eq_left hh]
    exact one_le_pow₀ ht
  have hu := (sum_le_sum h₀).trans hr
  rw [sum_const,nsmul_eq_mul,mul_one] at hu
  unfold unitError
  exact hu.trans_eq (mul_div_assoc _ _ _)

theorem plentiful {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A →
    ∃ f : ℕ → ℕ, Set.BijOn f (D : Set ℕ) (A : Set ℕ) ∧
      ∃ V ⊆ D, ((D \ V).card:ℝ) ≤ 670 * Real.log N * unitError N ∧
        ∀ d ∈ V, f d ∈ balanced C N A ∧ label N q d = label N q (f d) ∧
          part N (N-d) ≤ level N ∧ plenty C N q D A (label N q d) := by
  filter_upwards [ProfileMatching.matching hC,sparse_bound hC,long_bound,ProfileSquares.asymptotics]
    with N hm hb hu hn
  intro q hq hq' D A hs ht
  obtain ⟨f,hf,U,hU,hh,he⟩ := hm q hq hq' D A hs ht
  let S := sparse C N q D A
  let W := long N D
  let V := U \ (S ∪ W)
  have hv : V ⊆ D := Finset.sdiff_subset.trans hU
  refine ⟨f,hf,V,hv,?_,?_⟩
  · have hsub : D \ V ⊆ (D \ U) ∪ (S ∪ W) := by
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := Finset.mem_sdiff.mp hd
      by_cases h : d ∈ S ∪ W
      · exact mem_union_right _ h
      · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd₁,fun hm => hd₂ (Finset.mem_sdiff.mpr ⟨hm,h⟩)⟩)
    have hc : ((D \ V).card:ℝ) ≤ (D \ U).card + ((S.card:ℝ) + W.card) := by
      exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le S W) _))
    have hl := hn.2.1
    have hx := le_mul_of_one_le_left (show 0 ≤ unitError N by unfold unitError; positivity) hl
    have hb' : (S.card:ℝ) ≤ _ := hb q hq hq' D A hs ht
    have hu' : (W.card:ℝ) ≤ _ := hu D (fun _ h => (hs.1 _ h).2)
    linarith only [hc,hb',hu',hx,hh]
  · intro d hd
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_sdiff.mp hd
    have hd' := hU hd₁
    refine ⟨(he d hd₁).1,(he d hd₁).2,le_of_not_gt ?_,?_⟩
    · exact fun h => hd₂ (mem_union_right _ (mem_filter.mpr ⟨hd',h⟩))
    · by_contra h
      exact hd₂ (mem_union_left _ (mem_filter.mpr
        ⟨hd',mem_filter.mpr ⟨in_labelSet hq (hs.1 d hd').2,h⟩⟩))

end
end ProfileTypical

/-!
# Reassignment inside each class to avoid a family of previous bijections
-/
namespace ProfileAvoid
open Finset ProfileDivisors
open scoped Classical
noncomputable section

def forbidden (I : Finset ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ) := I.image (fun i => f i d)

theorem avoid {S U I : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hsize : S.card ≤ U.card) (hlarge : S.Nonempty → 2 * I.card ≤ U.card)
    (hf : ∀ i ∈ I, Set.InjOn (f i) (S : Set ℕ)) :
    ∃ g : ℕ → ℕ, Set.InjOn g (S : Set ℕ) ∧
      ∀ d ∈ S, g d ∈ U ∧ ∀ i ∈ I, g d ≠ f i d := by
  let family (d : ↥S) := U \ forbidden I f d
  have hh (s : Finset ↥S) : s.card ≤ (s.biUnion family).card := by
    rcases eq_empty_or_nonempty s with rfl|⟨d,hd⟩
    · simp
    by_cases h : s.card ≤ I.card
    · have h₁ := hlarge ⟨d.val,d.property⟩
      have h₂ : (forbidden I f d).card ≤ I.card := card_image_le
      have h₃ := le_card_sdiff (forbidden I f d) U
      have h₄ : family d ⊆ s.biUnion family := subset_biUnion_of_mem family hd
      refine le_trans ?_ (card_le_card h₄)
      unfold family
      omega
    · have hsub : U ⊆ s.biUnion family := by
        intro a ha
        by_contra hn
        let covered (i : ℕ) := s.filter (fun x : ↥S => f i x.val = a)
        have hu : s ⊆ I.biUnion covered := by
          intro x hx
          have hb : a ∈ forbidden I f x := by
            by_contra hh
            exact hn (mem_biUnion.mpr ⟨x,hx,Finset.mem_sdiff.mpr ⟨ha,hh⟩⟩)
          obtain ⟨i,hi,he⟩ := mem_image.mp hb
          exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,he⟩⟩
        have hb (i : ℕ) (hi : i ∈ I) : (covered i).card ≤ 1 := by
          refine card_le_one.mpr ?_
          intro x hx y hy
          exact Subtype.ext (hf i hi x.property y.property
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
        apply h
        simpa using ((card_le_card hu).trans card_biUnion_le).trans (sum_le_sum hb)
      have hs : s.card ≤ S.card := by simpa using card_le_univ s
      exact (hs.trans hsize).trans (card_le_card hsub)
  obtain ⟨g,hg,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective family).mp hh
  let p (d : ℕ) := if hd : d ∈ S then g ⟨d,hd⟩ else 0
  refine ⟨p,?_,?_⟩
  · intro x hx y hy heq
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [p,dite_eq_left hx,dite_eq_left hy] at heq
    exact congrArg Subtype.val (hg heq)
  · intro d hd
    rw [show p d = _ from dite_eq_left hd]
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp (hm ⟨d,hd⟩)
    exact ⟨ha,fun i hi he => hb (mem_image.mpr ⟨i,hi,he.symm⟩)⟩

theorem reassign {V D U A I : Finset ℕ} {N q : ℕ} {g : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (he : D.card = A.card) (hv : V ⊆ D) (hu : U ⊆ A)
    (hg : Set.InjOn g (V : Set ℕ)) (hmap : ∀ d ∈ V, g d ∈ U ∧ label N q d = label N q (g d))
    (hlarge : ∀ d ∈ V, 2 * I.card ≤ (U.filter fun a => label N q a = label N q d).card)
    (hf : ∀ i ∈ I, Set.InjOn (f i) (D : Set ℕ)) :
    ∃ p : ℕ → ℕ, Set.BijOn p (D : Set ℕ) (A : Set ℕ) ∧
      ∀ d ∈ V, p d ∈ U ∧ label N q d = label N q (p d) ∧ ∀ i ∈ I, p d ≠ f i d := by
  let S (v : ℕ × ℕ) := V.filter (fun d => label N q d = v)
  let T (v : ℕ × ℕ) := U.filter (fun a => label N q a = v)
  have aux (v : ℕ × ℕ) :
      ∃ w : ℕ → ℕ, Set.InjOn w (S v : Set ℕ) ∧
        ∀ d ∈ S v, w d ∈ T v ∧ ∀ i ∈ I, w d ≠ f i d := by
    have hs : S v ⊆ V := filter_subset _ _
    apply avoid _ _ (fun i hi => (hf i hi).mono (fun _ h => hv (hs h)))
    · apply card_le_card_of_injOn g _ (hg.mono (fun _ h => hs h))
      intro d hd
      obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
      obtain ⟨ha,hb⟩ := hmap _ hd₁
      exact mem_filter.mpr ⟨ha,hb.symm.trans hd₂⟩
    · rintro ⟨d,hd⟩
      obtain ⟨hd₁,rfl⟩ := mem_filter.mp hd
      exact hlarge _ hd₁
  choose w hw hwm using aux
  let r (d : ℕ) := w (label N q d) d
  have hr (d : ℕ) (hd : d ∈ V) :
      r d ∈ U ∧ label N q d = label N q (r d) ∧ ∀ i ∈ I, r d ≠ f i d := by
    obtain ⟨hm,hn⟩ := hwm (label N q d) d (mem_filter.mpr ⟨hd,rfl⟩)
    exact ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.symm,hn⟩
  have hinj : Set.InjOn r (V : Set ℕ) := by
    intro d hd e he' heq
    have hl : label N q d = label N q e := by
      rw [(hr d hd).2.1,heq,← (hr e he').2.1]
    unfold r at heq
    rw [hl] at heq
    exact hw _ (mem_filter.mpr ⟨hd,hl⟩) (mem_filter.mpr ⟨he',rfl⟩) heq
  obtain ⟨p,hp,hpr⟩ := ProfileMatching.complete he hv hinj (fun d h => hu (hr d h).1)
  refine ⟨p,hp,fun d hd => ?_⟩
  rw [hpr d hd]
  exact hr d hd

end
end ProfileAvoid

/-!
# A simultaneous family of bijections without reusing a good edge
-/
namespace ProfileFamily
open Finset Filter Real ProfileDivisors ProfileTransfer ProfileVariation ProfileTypical
  CharacterTransfer SwapAveraging
open scoped Classical
noncomputable section

def acceptable (C : ℝ) (N q : ℕ) (D A : Finset ℕ) (d a : ℕ) : Prop :=
  a ∈ balanced C N A ∧ label N q d = label N q a ∧
    part N (N-d) ≤ level N ∧ plenty C N q D A (label N q d)

theorem meaning {C : ℝ} {N q d a : ℕ} {D A : Finset ℕ}
    (hs : Shape N D A) (hd : d ∈ D) (ha : acceptable C N q D A d a) :
    a ∈ A ∧ SemiprimeReduction.central (C+1) N a ∧ d ≡ a [MOD q] ∧
      ∀ m : ℕ, m.primeFactors ⊆ (small N).primesLE → (m ∣ N-d ↔ m ∣ N-a) := by
  obtain ⟨ham,hcen⟩ := SemiprimeReduction.mem_core.mp ha.1
  exact ⟨ham,hcen,same_divisors (hs.1 _ hd).2 (hs.2.1 _ ham).2.1 ha.2.1⟩

def system (C : ℝ) (N : ℕ) (D A I : Finset ℕ) (Q : ℕ → ℕ)
    (f : ℕ → ℕ → ℕ) (V : ℕ → Finset ℕ) : Prop :=
  (∀ i ∈ I, Set.BijOn (f i) (D : Set ℕ) (A : Set ℕ) ∧ V i ⊆ D ∧
    ((D \ V i).card:ℝ) ≤ 670 * Real.log N * unitError N ∧
    ∀ d ∈ V i, acceptable C N (Q i) D A d (f i d)) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ d ∈ V i, d ∈ V j → f i d ≠ f j d

def fits (N : ℕ) (I : Finset ℕ) := 2 * (I.card:ℝ) * (level N:ℝ)^2 ≤ unitError N

theorem room {C : ℝ} {N q d : ℕ} {D A I : Finset ℕ}
    (hf : fits N I) (hq : 1 ≤ q) (hq' : q ≤ level N) (hd : d < N)
    (hp : part N (N-d) ≤ level N) (ht : plenty C N q D A (label N q d)) :
    2 * I.card ≤ ((balanced C N A).filter fun a => label N q a = label N q d).card := by
  have hm := part_pos N (Nat.sub_pos_of_lt hd)
  have h₀ : (q:ℝ) * part N (N-d) ≤ (level N:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hq' hp
  have h : 2 * (I.card:ℝ) ≤ threshold N q (label N q d) := by
    change _ ≤ unitError N / (q:ℝ) * (part N (N-d):ℝ)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_assoc,mul_comm (part N (N-d):ℝ)]
    exact (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans hf
  have h' := h.trans ht.2.1
  unfold countAt at h'
  exact_mod_cast h'

theorem simultaneous {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ (Q : ℕ → ℕ) (I : Finset ℕ), fits N I → (∀ i ∈ I, 1 ≤ Q i ∧ Q i ≤ level N) →
      ∃ f V, system C N D A I Q f V := by
  filter_upwards [plentiful hC] with N h
  intro D A hs ht Q I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨fun _ _ => 0,fun _ => ∅,by simp [system]⟩
  | @insert j I hj ih =>
    intro hfit hq
    have hsub : I ⊆ insert j I := subset_insert _ _
    have hfit' : fits N I := by
      apply le_trans _ hfit
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num)) (sq_nonneg _)
    obtain ⟨f,V,hf,hdiff⟩ := ih hfit' (fun i hi => hq i (hsub hi))
    obtain ⟨hq₁,hq₂⟩ := hq j (mem_insert_self _ _)
    obtain ⟨g,hg,U,hu,hb,hm⟩ := h (Q j) hq₁ hq₂ D A hs ht
    have h₁ : balanced C N A ⊆ A := fun _ ha => (SemiprimeReduction.mem_core.mp ha).1
    obtain ⟨p,hp,hp'⟩ := ProfileAvoid.reassign hs.2.2.1 hu h₁
      (hg.injOn.mono (fun _ hd => hu hd)) (N:=N) (q:=Q j) (I:=I) (f:=f)
      (fun d hd => ⟨(hm d hd).1,(hm d hd).2.1⟩)
      (fun d hd => room hfit' hq₁ hq₂ (hs.1 _ (hu hd)).2 (hm d hd).2.2.1 (hm d hd).2.2.2)
      (fun i hi => (hf i hi).1.injOn)
    refine ⟨Function.update f j p,Function.update V j U,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi'
      · simp only [Function.update_self]
        exact ⟨hp,hu,hb,fun d hd => ⟨(hp' d hd).1,(hp' d hd).2.1,(hm d hd).2.2⟩⟩
      · have hne : i ≠ j := fun heq => hj (heq ▸ hi')
        simp only [Function.update_of_ne hne]
        exact hf i hi'
    · intro i hi k hk hne
      by_cases hi' : i = j
      · subst i
        simp only [Function.update_self,Function.update_of_ne hne.symm]
        exact fun d hd _ => (hp' d hd).2.2 k ((mem_insert.mp hk).resolve_left hne.symm)
      · have hiI := (mem_insert.mp hi).resolve_left hi'
        by_cases hk' : k = j
        · subst k
          simp only [Function.update_self,Function.update_of_ne hi']
          exact fun d _ hd => ((hp' d hd).2.2 i hiI).symm
        · simp only [Function.update_of_ne hi',Function.update_of_ne hk']
          exact hdiff i hiI k ((mem_insert.mp hk).resolve_left hk') hne

end
end ProfileFamily

/-!
# All moduli in the range fit, and most rows have few missing entries
-/
namespace ProfileRows
open Finset Filter Real ProfileDivisors ProfileTransfer ProfileFamily
  SwapAveraging CharacterTransfer
open scoped Classical
noncomputable section

def moduli (N : ℕ) := Icc 1 (level N)
def missing (I : Finset ℕ) (V : ℕ → Finset ℕ) (d : ℕ) := I.filter fun i => d ∉ V i
def rows (N : ℕ) (D : Finset ℕ) (V : ℕ → Finset ℕ) :=
  D.filter fun d => Real.log N * (missing (moduli N) V d).card ≤ (level N:ℝ)

theorem width (N : ℕ) : (moduli N).card = level N := by simp [moduli]

theorem capacity :
    ∀ᶠ N : ℕ in atTop, 1 ≤ level N ∧ fits N (moduli N) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => Real.exp (Real.log N / 16)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hg.atTop_div_const (by norm_num : (0:ℝ) < 16))
  have ht : Tendsto level atTop atTop := tendsto_nat_floor_atTop.comp hx
  filter_upwards [ht.eventually (eventually_ge_atTop 4),payment (le_refl (0:ℝ))] with N h hp
  refine ⟨(by omega),?_⟩
  have hl : (4:ℝ) ≤ level N := by exact_mod_cast h
  have h₁ : 1 ≤ SemiprimeReduction.tolerance 0 N + 1 := by
    unfold SemiprimeReduction.tolerance
    simp
  have h₂ := (le_mul_of_one_le_right (show 0 ≤ (level N:ℝ)^4 by positivity) h₁).trans hp.1
  have h₃ := mul_le_mul_of_nonneg_right hl (show 0 ≤ (level N:ℝ)^3 by positivity)
  rw [fits,width]
  linarith only [h₂,h₃]

theorem all_moduli {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ f V, system C N D A (moduli N) id f V := by
  filter_upwards [simultaneous hC,capacity] with N h hfit
  intro D A hs ht
  exact h D A hs ht id (moduli N) hfit.2 (fun _ hi => mem_Icc.mp hi)

theorem count_missing (D I : Finset ℕ) (V : ℕ → Finset ℕ) :
    (∑ d ∈ D, ((missing I V d).card:ℝ)) = ∑ i ∈ I, ((D \ V i).card:ℝ) := by
  have h (d : ℕ) : ((missing I V d).card:ℝ) =
      ∑ i ∈ I, (if d ∉ V i then (1:ℝ) else 0) := by rw [sum_boole]; rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_boole,show D.filter (fun d => d ∉ V i) = D \ V i by ext; simp]

theorem row_bound {N : ℕ} {C : ℝ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (hl : 1 ≤ Real.log N) (hw : 1 ≤ level N) (h : system C N D A (moduli N) id f V) :
    ((D \ rows N D V).card:ℝ) ≤ 670 * N / (Real.log N)^3 := by
  have h₀ (d : ℕ) (hd : d ∈ D \ rows N D V) :
      (level N:ℝ) ≤ Real.log N * (missing (moduli N) V d).card := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hd
    exact (lt_of_not_ge (fun he => h₂ (mem_filter.mpr ⟨h₁,he⟩))).le
  have h₁ := sum_le_sum h₀
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ : (∑ d ∈ D \ rows N D V, ((missing (moduli N) V d).card:ℝ)) ≤
      ∑ d ∈ D, ((missing (moduli N) V d).card:ℝ) :=
    sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  rw [count_missing D] at h₂
  have h₃ := h₂.trans (sum_le_sum (fun i hi => (h.1 i hi).2.2.1))
  rw [sum_const,nsmul_eq_mul,width] at h₃
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < level N by positivity)
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hl))).trans_eq ?_
  have := zero_lt_one.trans_le hl
  unfold unitError
  field_simp

theorem distinct {N d : ℕ} {C : ℝ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (h : system C N D A (moduli N) id f V) (hd : d ∈ rows N D V) :
    ∃ J ⊆ moduli N, Real.log N * ((moduli N \ J).card:ℝ) ≤ level N ∧
      Set.InjOn (fun q => f q d) (J : Set ℕ) ∧
      ∀ q ∈ J, acceptable C N q D A d (f q d) := by
  let J := (moduli N).filter fun q => d ∈ V q
  refine ⟨J,filter_subset _ _,?_,?_,?_⟩
  · rw [show moduli N \ J = missing (moduli N) V d by ext; simp [J,missing]; tauto]
    exact (mem_filter.mp hd).2
  · intro i hi j hj he
    obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
    obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
    exact by_contra (fun hne => h.2 i hi₁ j hj₁ hne d hi₂ hj₂ he)
  · intro q hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    exact (h.1 q h₁).2.2.2 d h₂

end
end ProfileRows

/-!
# A simple bipartite graph, with the moduli as edge colours
-/
namespace ProfileGraph
open Finset Filter Real ProfileFamily ProfileRows ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

def edge (N : ℕ) (f : ℕ → ℕ → ℕ) (V : ℕ → Finset ℕ) (d a : ℕ) : Prop :=
  ∃ q ∈ moduli N, d ∈ V q ∧ f q d = a

def right (G : ℕ → ℕ → Prop) (W : Finset ℕ) (d : ℕ) : ℝ :=
  ((W.filter (fun a => G d a)).card:ℝ)

def left (G : ℕ → ℕ → Prop) (U : Finset ℕ) (a : ℕ) : ℝ :=
  ((U.filter (fun d => G d a)).card:ℝ)

def edges (G : ℕ → ℕ → Prop) (U W : Finset ℕ) := ∑ d ∈ U, right G W d

theorem reverse (G : ℕ → ℕ → Prop) (U W : Finset ℕ) :
    edges G U W = ∑ a ∈ W, left G U a := by
  unfold edges right left
  simp_rw [← sum_boole]
  rw [sum_comm]

theorem degree_right (N : ℕ) (f : ℕ → ℕ → ℕ) (V : ℕ → Finset ℕ) (W : Finset ℕ) (d : ℕ) :
    right (edge N f V) W d ≤ level N := by
  have h : W.filter (fun a => edge N f V d a) ⊆ (moduli N).image (fun q => f q d) := by
    intro a ha
    obtain ⟨q,hq,_,heq⟩ := (mem_filter.mp ha).2
    exact mem_image.mpr ⟨q,hq,heq⟩
  exact Nat.cast_le.mpr (((card_le_card h).trans card_image_le).trans_eq (width N))

theorem degree_left {C : ℝ} {N : ℕ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (h : system C N D A (moduli N) id f V) (U : Finset ℕ) (a : ℕ) :
    left (edge N f V) U a ≤ level N := by
  let s (q : ℕ) := (V q).filter (fun d => f q d = a)
  have hsub : U.filter (fun d => edge N f V d a) ⊆ (moduli N).biUnion s := by
    intro d hd
    obtain ⟨q,hq,hv,heq⟩ := (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hv,heq⟩⟩
  have hc (q : ℕ) (hq : q ∈ moduli N) : (s q).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro d hd e he
    obtain ⟨hd₁,hd₂⟩ := mem_filter.mp hd
    obtain ⟨he₁,he₂⟩ := mem_filter.mp he
    have hh := h.1 q hq
    exact hh.1.injOn (hh.2.1 hd₁) (hh.2.1 he₁) (hd₂.trans he₂.symm)
  apply Nat.cast_le.mpr
  simpa only [sum_const,smul_eq_mul,mul_one,width] using
    ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum hc)

theorem bounds {C : ℝ} {N : ℕ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (h : system C N D A (moduli N) id f V) (U W : Finset ℕ) :
    edges (edge N f V) U W ≤ U.card * (level N:ℝ) ∧
    edges (edge N f V) U W ≤ W.card * (level N:ℝ) := by
  constructor
  · simpa [edges] using sum_le_sum (s:=U) (fun d _ => degree_right N f V W d)
  · rw [reverse]
    simpa using sum_le_sum (s:=W) (fun a _ => degree_left h U a)

theorem dense {C : ℝ} {N : ℕ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (hl : 8 ≤ Real.log N) (h : system C N D A (moduli N) id f V)
    {R : Finset ℕ} (hr : R ⊆ rows N D V) :
    (7/8:ℝ)*R.card * level N ≤ edges (edge N f V) R (balanced C N A) := by
  have hh (d : ℕ) (hd : d ∈ R) :
      (7/8:ℝ) * level N ≤ right (edge N f V) (balanced C N A) d := by
    let J := (moduli N).filter (fun q => d ∈ V q)
    have hj : J ⊆ moduli N := filter_subset _ _
    have hcost : Real.log N * ((moduli N \ J).card:ℝ) ≤ level N := by
      rw [show moduli N \ J = missing (moduli N) V d by ext; simp [J,missing]; tauto]
      exact (mem_filter.mp (hr hd)).2
    have hinj : Set.InjOn (fun q => f q d) (J : Set ℕ) := by
      intro i hi j hj' he
      exact by_contra (fun hne => h.2 i (hj hi) j (hj hj') hne d
        (mem_filter.mp hi).2 (mem_filter.mp hj').2 he)
    have hs : J.image (fun q => f q d) ⊆ (balanced C N A).filter (fun a => edge N f V d a) := by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
      have hmem := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨((h.1 q (hj hq)).2.2.2 d hmem).1,q,hj hq,hmem,rfl⟩
    have hc := card_le_card hs
    rw [card_image_of_injOn hinj] at hc
    refine le_trans ?_ (Nat.cast_le.mpr hc)
    have hj' : ((moduli N \ J).card:ℝ) + J.card = level N := by
      exact_mod_cast (card_sdiff_add_card_eq_card hj).trans (width N)
    linarith only [hcost,hj',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (moduli N \ J).card)]
  refine (le_of_eq ?_).trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul]
  ring

end
end ProfileGraph

/-!
# A large induced subgraph of large minimum degree on both sides
-/
namespace ProfilePruning
open Finset Filter Real ProfileFamily ProfileRows ProfileDivisors ProfileTransfer
  ProfileGraph SwapAveraging
open scoped Classical
noncomputable section

def score (G : ℕ → ℕ → Prop) (X : ℝ) (U W : Finset ℕ) :=
  edges G U W - ((U.card:ℝ) + W.card) * X / 4

theorem local_degree {e t a b x v y : ℝ} (h : t - (b+y)*x/4 ≤ e - (a+y)*x/4)
    (hc : b+1 = a) (he : t+v = e) : x/4 ≤ v := by
  rw [← hc,← he] at h
  linarith only [h]

theorem maximize (R B : Finset ℕ) (g : Finset ℕ → Finset ℕ → ℝ) :
    ∃ U ⊆ R, ∃ W ⊆ B, ∀ U' ⊆ R, ∀ W' ⊆ B, g U' W' ≤ g U W := by
  let P := R.powerset ×ˢ B.powerset
  have hp (u v : Finset ℕ) : (u,v) ∈ P ↔ u ⊆ R ∧ v ⊆ B := by
    unfold P
    rw [mem_product,mem_powerset,mem_powerset]
  have hne : P.Nonempty := ⟨(R,B),(hp R B).mpr ⟨Subset.refl _,Subset.refl _⟩⟩
  obtain ⟨⟨U,W⟩,huw,hmax⟩ := exists_max_image P (Function.uncurry g) hne
  obtain ⟨hu,hw⟩ := (hp U W).mp huw
  exact ⟨U,hu,W,hw,fun u h v k => hmax (u,v) ((hp u v).mpr ⟨h,k⟩)⟩

theorem trim_right {G : ℕ → ℕ → Prop} {X : ℝ} {U W : Finset ℕ} {d : ℕ}
    (hd : d ∈ U) (h : score G X (U.erase d) W ≤ score G X U W) :
    X / 4 ≤ right G W d := by
  have he : ((U.erase d).card:ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hd
  unfold score at h
  exact local_degree h he (sum_erase_add U (right G W) hd)

theorem trim_left {G : ℕ → ℕ → Prop} {X : ℝ} {U W : Finset ℕ} {a : ℕ}
    (ha : a ∈ W) (h : score G X U (W.erase a) ≤ score G X U W) :
    X / 4 ≤ left G U a := by
  have he : ((W.erase a).card:ℝ) + 1 = W.card := by exact_mod_cast card_erase_add_one ha
  rw [score,score,ProfileGraph.reverse,ProfileGraph.reverse] at h
  rw [add_comm (U.card:ℝ),add_comm (U.card:ℝ)] at h
  exact local_degree h he (sum_erase_add W (left G U) ha)

theorem prune (G : ℕ → ℕ → Prop) (X : ℝ) (R B : Finset ℕ) :
    ∃ U ⊆ R, ∃ W ⊆ B, score G X R B ≤ score G X U W ∧
      (∀ d ∈ U, X / 4 ≤ right G W d) ∧ (∀ a ∈ W, X / 4 ≤ left G U a) := by
  obtain ⟨U,hu,W,hw,hmax⟩ := maximize R B (score G X)
  exact ⟨U,hu,W,hw,hmax _ (Subset.refl _) _ (Subset.refl _),
    fun d hd => trim_right hd (hmax _ ((erase_subset d U).trans hu) W hw),
    fun a ha => trim_left ha (hmax U hu _ ((erase_subset a W).trans hw))⟩

theorem large {C : ℝ} {N : ℕ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (hl : 8 ≤ Real.log N) (hx : 1 ≤ level N) (hs : Shape N D A)
    (h : system C N D A (moduli N) id f V)
    {R : Finset ℕ} (hr : R ⊆ rows N D V) (hbig : 7 * (D.card:ℝ) ≤ 8 * R.card) :
    ∃ U ⊆ R, ∃ W ⊆ balanced C N A,
      (D.card:ℝ) / 4 ≤ U.card ∧ (D.card:ℝ) / 4 ≤ W.card ∧
      (∀ d ∈ U, (level N:ℝ) / 4 ≤ right (edge N f V) W d) ∧
      (∀ a ∈ W, (level N:ℝ) / 4 ≤ left (edge N f V) U a) := by
  let G := edge N f V
  let B := balanced C N A
  have hsub : B ⊆ A := fun _ ha => (SemiprimeReduction.mem_core.mp ha).1
  have hb : (B.card:ℝ) ≤ D.card := Nat.cast_le.mpr ((card_le_card hsub).trans_eq hs.2.2.1.symm)
  have hr' : (R.card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_le_card (hr.trans (filter_subset _ _)))
  have hx' : (0:ℝ) < level N := by positivity
  have hlow : D.card / (4:ℝ) * level N ≤ score G (level N) R B := by
    have hu : (7/8:ℝ)*R.card*level N ≤ edges G R B := dense hl h hr
    unfold score
    linarith only [hu,mul_le_mul_of_nonneg_right hb hx'.le,mul_le_mul_of_nonneg_right hr' hx'.le,
      mul_le_mul_of_nonneg_right hbig hx'.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) D.card) hx'.le]
  obtain ⟨U,hu,W,hw,hc,hd,ha⟩ := prune G (level N) R B
  have he : D.card / (4:ℝ) * level N ≤ edges G U W := (hlow.trans hc).trans
    (sub_le_self _ (by positivity))
  obtain ⟨h₁,h₂⟩ := bounds h U W
  exact ⟨U,hu,W,hw,le_of_mul_le_mul_right (he.trans h₁) hx',
    le_of_mul_le_mul_right (he.trans h₂) hx',hd,ha⟩

end
end ProfilePruning

/-!
# Original U4 is equivalent to bounding the surviving side of these dense graphs

The estimate in Claim remains open. No condition is added to Shape or Tests.
-/
namespace ProfileReduction
open Finset Filter Real ProfileFamily ProfileRows ProfileDivisors ProfileTransfer
  ProfileGraph SwapAveraging CharacterTransfer PairedAsymptotic WindowSpread
open scoped Classical
noncomputable section

def residual (C : ℝ) (k N : ℕ) (D A : Finset ℕ) (V : ℕ → Finset ℕ) :=
  leftover C k N D A ∩ rows N D V

theorem subset_free (C : ℝ) (k N : ℕ) (D A : Finset ℕ) :
    leftover C k N D A ⊆ Restorable.free N D A :=
  Finset.sdiff_subset.trans (Finset.sdiff_subset.trans
    (Finset.sdiff_subset.trans Finset.sdiff_subset))

theorem discard {N : ℕ} {C : ℝ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (k : ℕ) (hl : 1 ≤ Real.log N) (hll : 1 ≤ Real.log (Real.log N)) (hx : 1 ≤ level N)
    (h : system C N D A (moduli N) id f V) :
    ((leftover C k N D A).card:ℝ) ≤ (residual C k N D A V).card + 670 * scale N := by
  let R := leftover C k N D A
  have hr : R ⊆ D := (subset_free C k N D A).trans Finset.sdiff_subset
  have hs : R \ rows N D V ⊆ D \ rows N D V :=
    fun _ h => Finset.mem_sdiff.mpr ⟨hr (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
  have hh := (Nat.cast_le.mpr (card_le_card hs)).trans (row_bound hl hx h)
  have hscale : 670 * N / (Real.log N)^3 ≤ 670 * scale N := by
    rw [scale,← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hll)) (by positivity)
  have hc : ((R \ rows N D V).card:ℝ) + (residual C k N D A V).card = R.card := by
    exact_mod_cast card_sdiff_add_card_inter R (rows N D V)
  change (R.card:ℝ) ≤ _
  linarith only [hc,hh,hscale]

def obstruction (C : ℝ) (k N : ℕ) (D A U W : Finset ℕ)
    (f : ℕ → ℕ → ℕ) (V : ℕ → Finset ℕ) : Prop :=
  system C N D A (moduli N) id f V ∧
  U ⊆ residual C k N D A V ∧ W ⊆ balanced C N A ∧
  (D.card:ℝ) / 4 ≤ U.card ∧ (D.card:ℝ) / 4 ≤ W.card ∧
  (∀ d ∈ U, (level N:ℝ) / 4 ≤ right (edge N f V) W d) ∧
  (∀ a ∈ W, (level N:ℝ) / 4 ≤ left (edge N f V) U a)

theorem dichotomy {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        (D.card:ℝ) ≤ B * scale N ∨ ∃ U W f V, obstruction C k N D A U W f V := by
  obtain ⟨R,hR,hr⟩ := WindowSpread.controls hC
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let B := 8 * (WindowSpread.loss C R k + 670)
  have hB : 0 < B := by
    have := MarkedUniform.constant_pos hC
    have := LocalCapacity.positive hC
    have hk' : 0 < LogWindow.costK k := by unfold LogWindow.costK; positivity
    unfold B WindowSpread.loss
    positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [hr,all_moduli hC,ProfileRows.capacity,ProfileSquares.asymptotics,
    hg.eventually (eventually_ge_atTop 8)] with N hu he hx hl hL
  intro heven D A hs ht
  by_cases hb : (D.card:ℝ) ≤ B * scale N
  · exact Or.inl hb
  right
  obtain ⟨f,V,h⟩ := he D A hs ht
  have hh := discard k hl.2.1 hl.2.2.1 hx.1 h
  have hbig : 7 * (D.card:ℝ) ≤ 8 * (residual C k N D A V).card := by
    unfold B at hb
    linarith only [hu heven k hk D A hs ht,hh,lt_of_not_ge hb]
  obtain ⟨U,hU,W,hW,hrest⟩ := ProfilePruning.large hL hx.1 hs h inter_subset_right hbig
  exact ⟨U,W,f,V,h,hU,hW,hrest⟩

def Claim (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U W f V, obstruction C k N D A U W f V → (U.card:ℝ) ≤ M * scale N

theorem exact_graph {k : ℕ} (hk : 1 ≤ k) : SemiprimeReduction.Published ↔ Claim k := by
  rw [ExplicitCertificates.exact_free]
  constructor
  · intro h C hC
    obtain ⟨M,hM,he⟩ := h C hC
    refine ⟨M,hM,?_⟩
    filter_upwards [he] with N hn
    intro heven D A hs ht U W f V hg
    have hsub : U ⊆ Restorable.free N D A :=
      (hg.2.1.trans inter_subset_left).trans (subset_free C k N D A)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hn heven D A hs ht)
  · intro h C hC
    obtain ⟨M,hM,he⟩ := h C hC
    obtain ⟨B,hB,hd⟩ := dichotomy hC hk
    refine ⟨B + 4*M,by positivity,?_⟩
    filter_upwards [he,hd] with N hn hr
    intro heven D A hs ht
    have hsub : Restorable.free N D A ⊆ D := Finset.sdiff_subset
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    have hpos := MarkedUniform.scale_nonneg N
    rcases hr heven D A hs ht with hb|⟨U,W,f,V,hg⟩
    · rw [add_mul]
      exact le_add_of_le_of_nonneg hb (by positivity)
    · linarith only [hn heven D A hs ht U W f V hg,hg.2.2.2.1,mul_nonneg hB.le hpos]

end
end ProfileReduction
