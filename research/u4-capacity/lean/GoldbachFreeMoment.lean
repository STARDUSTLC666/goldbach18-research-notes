import GoldbachRootRemaining

/-!
# Uniform fourth moment for the linear Selberg sum at any auxiliary target
-/

namespace FreeMoment
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PrimeFamilies SieveDiagonal SquareSieve DivisorMoments LocalCounts

def support (z M n : ℕ) := (Icc 1 z).filter fun d => Squarefree d ∧ n*n ≡ n*M [MOD d]

theorem joins {z M n a b : ℕ} (ha : a ∈ support z M n) (hb : b ∈ support z M n) :
    a.lcm b ∈ support (z*z) M n := by
  obtain ⟨ha',hs,hr⟩ := mem_filter.mp ha
  obtain ⟨hb',ht,hu⟩ := mem_filter.mp hb
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha'
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb'
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.lcm_pos ha₁ hb₁,
    (Nat.lcm_le_mul ha₁ hb₁).trans (Nat.mul_le_mul ha₂ hb₂)⟩,?_,
    Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨hr,hu⟩⟩
  rw [lcm_value hs ht]
  exact ((good.factors a).union (good.factors b)).sq

def four (s : Finset ℕ) := (s ×ˢ s) ×ˢ (s ×ˢ s)

theorem four_card (s : Finset ℕ) : (four s).card = s.card^4 := by
  simp only [four,card_product]
  ring

theorem cover {N z : ℕ} (hz : z^4 ≤ N) (M n : ℕ) :
    four (support z M n) ⊆ (support N M n).biUnion (fun d => four d.divisors) := by
  rintro ⟨⟨a,b⟩,c,e⟩ h
  simp only [four,mem_product] at h
  obtain ⟨⟨ha,hb⟩,hc,he⟩ := h
  let d := (a.lcm b).lcm (c.lcm e)
  have hm : d ∈ support N M n := by
    obtain ⟨hh,rr⟩ := mem_filter.mp (joins (joins ha hb) (joins hc he))
    have hh' := mem_Icc.mp hh
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hh'.1,hh'.2.trans ?_⟩,rr⟩
    simpa only [show z*z*(z*z) = z^4 by ring] using hz
  have h0 := (Nat.ne_of_gt (show 0 < d from (mem_Icc.mp (mem_filter.mp hm).1).1))
  have h₁ : a.lcm b ∣ d := Nat.dvd_lcm_left _ _
  have h₂ : c.lcm e ∣ d := Nat.dvd_lcm_right _ _
  refine mem_biUnion.mpr ⟨d,hm,?_⟩
  simp only [four,mem_product,Nat.mem_divisors]
  exact ⟨⟨⟨(Nat.dvd_lcm_left _ _).trans h₁,h0⟩,⟨(Nat.dvd_lcm_right _ _).trans h₁,h0⟩⟩,
    ⟨(Nat.dvd_lcm_left _ _).trans h₂,h0⟩,⟨(Nat.dvd_lcm_right _ _).trans h₂,h0⟩⟩

theorem point {N z M : ℕ} (he : Even M) (hp : 1 ≤ z) (hz : z^4 ≤ N) (n : ℕ) :
    (((coeffs he hp).kernel M).weight n)^2 ≤
      ∑ d ∈ support N M n, tau d ^ 4 := by
  let w := coeffs he hp
  have h : |w.linear M n| ≤ ((support z M n).card:ℝ) := by
    have ha (d : ℕ) (hd : d ∈ Icc 1 z) :
        |w.atom M d n| ≤ if Squarefree d ∧ n*n ≡ n*M [MOD d] then (1:ℝ) else 0 := by
      split
      · exact w.atom_bound M n hd
      next hh =>
        by_cases hr : n*n ≡ n*M [MOD d]
        · have ht : ¬Squarefree d := fun ht => hh ⟨ht,hr⟩
          simp [w,Coeff.atom,coeffs,SieveDiagonal.coef,ht]
        · simp [Coeff.atom,hr]
    unfold Coeff.linear
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ha).trans ?_)
    rw [sum_boole]
    exact le_rfl
  have hs := (card_le_card (cover hz M n)).trans card_biUnion_le
  simp only [four_card] at hs
  rw [Coeff.value,← pow_mul,← show (4:ℕ) = 2*2 by decide,← show |w.linear M n|^4 =
    w.linear M n ^ 4 from Even.pow_abs (by decide : Even 4) _]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 4).trans ?_
  unfold tau
  exact_mod_cast hs

theorem roots_le (M : ℕ) {d : ℕ} (hs : Squarefree d) :
    ((roots M d).card:ℝ) ≤ tau d := by
  have hc := count_value M (good.factors d)
  rw [value_pf hs] at hc
  rw [hc]
  have hd : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  rw [hd,← prod_mul_distrib]
  refine le_trans ?_ (WindowIncidence.divisors (Nat.pos_of_ne_zero hs.ne_zero))
  rw [← prod_const]
  apply prod_le_prod₀
  · exact fun p hp => mul_nonneg (Nat.cast_nonneg _) (theta_pos M (good.factors _ p hp)).le
  · intro p hp
    have ht : (0:ℝ) < p := by exact_mod_cast (good.factors _ _ hp).pos
    simpa only [mul_div_cancel₀ _ ht.ne'] using
      mul_le_mul_of_nonneg_left (theta_le M (good.factors _ p hp)) ht.le

theorem shifted_blocks (M b k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ range (d*k), if (i+b)*(i+b) ≡ (i+b)*M [MOD d] then (1:ℝ) else 0) =
      (k:ℝ) * (roots M d).card := by
  rw [← count_blocks]
  by_cases hk : k = 0
  · simp [hk]
  let f (i : ℕ) : ℝ := if i*i ≡ i*M [MOD d] then 1 else 0
  have h : PeriodicAt (d*k) f := by
    intro i j he
    simp only [f,root_congr (N:=M) (he.of_dvd (dvd_mul_right d k))]
  have hp : 0 < d*k := Nat.mul_pos hd (Nat.pos_of_ne_zero hk)
  have ho := ClassProgression.shifted_mean (b:=b) hp h
  unfold mean at ho
  exact (div_left_inj₀ (by exact_mod_cast hp.ne' : ((d*k:ℕ):ℝ) ≠ 0)).mp ho

theorem columns (M b : ℕ) {N d : ℕ} (hd : d ∈ Icc 1 N) :
    (∑ n ∈ range N, if Squarefree d ∧ (n+b)*(n+b) ≡ (n+b)*M [MOD d] then tau d^4 else 0) ≤
      2*(N:ℝ)*(tau d^5/d) := by
  have ht := tau_pos d
  by_cases hs : Squarefree d
  · have h₀ : 0 < d := (mem_Icc.mp hd).1
    have h₁ : (0:ℝ) < d := by exact_mod_cast h₀
    have h₂ : ((N/d+1:ℕ):ℝ) ≤ 2*(N:ℝ) / d := by
      rw [le_div_iff₀ h₁]
      exact_mod_cast (show (N/d+1)*d ≤ 2*N by
        rw [mul_comm, Nat.mul_succ]
        have := Nat.mul_div_le N d
        have := (mem_Icc.mp hd).2
        omega)
    have hb := sum_le_sum_of_subset_of_nonneg
      (f:=fun n : ℕ => if (n+b)*(n+b) ≡ (n+b)*M [MOD d] then (1:ℝ) else 0)
      (range_mono (Nat.lt_mul_div_succ N h₀).le) (fun _ _ _ => by split <;> norm_num)
    rw [shifted_blocks M b _ h₀] at hb
    have hh := mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul h₂ (roots_le M hs) (Nat.cast_nonneg _) (by positivity)))
      (pow_nonneg ht 4)
    rw [sum_mul] at hh
    simp only [hs,true_and,ite_mul,one_mul,zero_mul] at hh ⊢
    exact hh.trans_eq (by ring)
  · simp only [hs,false_and,ite_false,sum_const_zero]
    positivity

theorem moment_raw {N z M : ℕ} (he : Even M) (hp : 1 ≤ z) (hz : z^4 ≤ N) (b : ℕ) :
    ∑ n ∈ range N, (((coeffs he hp).kernel M).weight (n+b))^2 ≤
      2*(N:ℝ)*(1+Real.log N)^32 := by
  refine (sum_le_sum (s:=range N) (fun n _ => point he hp hz (n+b))).trans ?_
  simp only [support,sum_filter]
  rw [sum_comm]
  refine (sum_le_sum (fun d hd => columns M b hd)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_bound 5 N) (by positivity)

theorem moment {N R z M : ℕ} (he : Even M) (hp : 1 ≤ z)
    (hz : z^4 ≤ R) (hR : R ≤ N) (hL : (2:ℝ)^33 ≤ Real.log N) (b : ℕ) :
    ∑ n ∈ range R, (((coeffs he hp).kernel M).weight (n+b))^2 ≤
      (R:ℝ)*(Real.log N)^33 := by
  have h₂ := Real.log_natCast_nonneg N
  have h₃ : 1 ≤ Real.log N := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hL
  refine (moment_raw he hp hz b).trans ?_
  have h₁ := Real.log_le_log (by exact_mod_cast (show 0 < R from
    (one_le_pow₀ hp).trans hz) : (0:ℝ) < R) (Nat.cast_le.mpr hR)
  have hr := Real.log_natCast_nonneg R
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log R)
    (by linarith only [h₃,h₁] : 1+Real.log R ≤ 2*Real.log N) 32
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_
  rw [mul_pow,show 2*(R:ℝ)*(2^32*Real.log N^32) = R*(2^33*Real.log N^32) by ring,
    pow_succ' (Real.log N) 32]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (by positivity)

end
end FreeMoment
