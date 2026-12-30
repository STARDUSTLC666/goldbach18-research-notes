import GoldbachFrame

/-!
# Simultaneous prime blocks for a growing number of product intervals
-/

namespace ManyLayers
open Filter Finset Real PrimeBand PrimeTest PrimeLayer PrimePair ShortStock NarrowTest
  TwistLevels TwistMask SwapAveraging ResidueSwap
open scoped Classical
noncomputable section

def regularBlocks (N : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → root N ≤ x^2 → 32*x ≤ N →
    1 ≤ x ∧ 8*x ≤ (block x).card*L N ∧ (block x).card*L N ≤ 256*x

theorem intervals : ∀ᶠ N : ℕ in atTop, regularBlocks N := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1:ℝ)).and (TwistLevels.interval.and
      (show ∀ᶠ x : ℝ in atTop, ((primes (32*x)).card:ℝ) ≤ 2*(32*x)/log (32*x) by
        filter_upwards [(tendsto_id.const_mul_atTop
          (show (0:ℝ)<32 by norm_num)).eventually pi_bounds] with x h
        exact h.2)))
  filter_upwards [roots.eventually (eventually_ge_atTop (K^2))] with N hn
  intro x hx hsq hu
  have hk : K ≤ x := by nlinarith
  obtain ⟨hl,hw,hp⟩ := hK x hk
  have hv : (N:ℝ) ≤ x^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact (sq_sqrt (Nat.cast_nonneg N)).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) hsq 2)
  exact ⟨hl,PrimeTest.lower hl hu hw,PrimeTest.upper hl hu hv hp⟩

theorem lengths :
    ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, (64:ℝ)^j ≤ L N ∧
      ell N ≤ 128*j ∧ 128*(j:ℝ) ≤ L N := by
  filter_upwards [grow.eventually (eventually_ge_atTop 64),logpower 1 128] with N hl hh
  obtain ⟨j,hj,hu⟩ := exists_nat_pow_near
    (show 1 ≤ L N by linarith) (show (1:ℝ)<64 by norm_num)
  have hj' : 1 ≤ j := by
    by_contra! hn
    rw [show j=0 by omega] at hu
    norm_num at hu
    linarith
  have h₀ : 1 ≤ (j:ℝ) := by exact_mod_cast hj'
  have hx : 1 ≤ Real.log 64 := by
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hy : Real.log 64 ≤ 63 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)).trans (by norm_num)
  have ha := Real.log_le_log (by positivity : (0:ℝ)<64^j) hj
  have hb := Real.log_le_log (by linarith : 0 < L N) hu.le
  rw [Real.log_pow] at ha
  rw [Real.log_pow,Nat.cast_succ] at hb
  rw [pow_one] at hh
  change 128*log (L N) ≤ L N at hh
  refine ⟨j,hj,?_,?_⟩
  · unfold ell
    nlinarith
  nlinarith

theorem one_layer {N : ℕ} (hg : regularBlocks N)
    (hl : 128 ≤ L N) (hs : 4096^2*L N^2 ≤ root N) (d : ℕ)
    {b : ℝ} (hb : 1 ≤ b) (hv : b ≤ L N) :
    ∃ A : Finset ℕ, confined N A ∧
      (∀ n ∈ A, root N < 4096*b*n.minFac ∧ 128*b*n.minFac ≤ root N) ∧
      ((N:ℝ) ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(N:ℝ) ∧
      (NarrowTest.Control N d → flat (bound N) (err N (2*d+4)) A) := by
  let x := root N / (4096*b)
  let y := b*root N
  have hb' : 0 < b := by linarith
  have hl' : 0 < L N := by linarith
  have hr : 0 < root N := lt_of_lt_of_le (by positivity) hs
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : x*(4096*b) = root N := div_mul_cancel₀ _ (by positivity)
  have hb₁ : (4096*b)^2 ≤ root N := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb'.le hv 2) (by positivity)).trans hs
  have hy₁ : root N ≤ y := le_mul_of_one_le_left hr.le hb
  have hx₁ : 32*x < root N := by nlinarith only [hx,hb,he]
  have hx₂ : root N ≤ x^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (4096*b)^2 by positivity)
    rw [← mul_pow,he,sq (root N)]
    exact mul_le_mul_of_nonneg_left hb₁ hr.le
  have hr₁ : 1 ≤ root N := by nlinarith only [hb,hb₁]
  have hy₂ : root N ≤ y^2 := hy₁.trans (le_self_pow₀ (hr₁.trans hy₁) (by decide))
  have hy₃ : 32*y ≤ N := by
    have hj : 32*b ≤ root N := by nlinarith only [hb,hb₁]
    rw [← show root N^2 = (N:ℝ) from sq_sqrt (Nat.cast_nonneg N)]
    unfold y
    linarith only [mul_le_mul_of_nonneg_right hj hr.le]
  have hx₃ := hx₁.trans_le hy₁
  obtain ⟨hx',h₁,h₂⟩ := hg x hx hx₂ (by linarith)
  obtain ⟨hy',h₃,h₄⟩ := hg y hy hy₂ hy₃
  have heq : 4096*x*y = N := by
    rw [show 4096*x*y = x*(4096*b)*root N by unfold y; ring,he,← sq]
    exact sq_sqrt (Nat.cast_nonneg _)
  have hy₄ : y ≤ root N * L N := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hv hr.le
  refine ⟨products x y,⟨fun n h => (props hx' hy' hx₃ heq h).1,
    fun n h => interval_product hx' hy' hx₃ heq hy₄ h⟩,?_,?_,?_,
    NarrowTest.uniform hx' hy' hx₃ heq hl hy₄⟩
  · intro n hn
    obtain ⟨_,hn₁,hn₂⟩ := props hx' hy' hx₃ heq hn
    constructor
    · linarith only [he,mul_lt_mul_of_pos_left hn₁ hb']
    · linarith only [he,mul_le_mul_of_nonneg_left hn₂ hb'.le]
  · rw [size hx' hy' hx₃,Nat.cast_mul]
    linarith only [heq,mul_le_mul h₁ h₃ (by positivity) (by positivity)]
  · rw [size hx' hy' hx₃,Nat.cast_mul]
    linarith only [heq,mul_le_mul h₂ h₄ (by positivity) (by positivity)]

theorem stack {N : ℕ} (hg : regularBlocks N)
    (hl : 128 ≤ L N) (hs : 4096^2*L N^2 ≤ root N) (d j : ℕ)
    (hv : (64:ℝ)^j ≤ L N) :
    ∃ A : Finset ℕ, confined N A ∧
      (∀ n ∈ A, root N < 128*(64:ℝ)^j*n.minFac) ∧
      ((j:ℝ)*N ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(j:ℝ)*N ∧
      (NarrowTest.Control N d → flat (bound N) (j*err N (2*d+4)) A) := by
  induction j with
  | zero =>
    refine ⟨∅,by simp [confined,regular],by simp,by simp,by simp,?_⟩
    intro _ q _ χ _
    simp [test]
  | succ j ih =>
    have hv' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64)
      (Nat.le_succ j)).trans hv
    obtain ⟨S,hs,h₁,h₂,h₃,h₄⟩ := one_layer hg hl hs d (one_le_pow₀ (by norm_num)) hv'
    obtain ⟨T,ht,h₅,h₆,h₇,h₈⟩ := ih hv'
    have hd : Disjoint T S :=
      disjoint_left.mpr fun n hn hn' => (h₅ n hn).not_ge (h₁ n hn').2
    have hc : ((T ∪ S).card:ℝ) = T.card + (S.card:ℝ) := by
      rw [card_union_of_disjoint hd,Nat.cast_add]
    refine ⟨T ∪ S,?_,?_,?_,?_,?_⟩
    · exact ⟨fun n hn => (mem_union.mp hn).elim (ht.1 n) (hs.1 n),
        fun n hn => (mem_union.mp hn).elim (ht.2 n) (hs.2 n)⟩
    · intro n hn
      have hn' : 0 ≤ (64:ℝ)^j * n.minFac := by positivity
      rw [pow_succ]
      rcases mem_union.mp hn with h|h
      · linarith only [hn',h₅ n h]
      linarith only [hn',(h₁ n h).1]
    · rw [hc,Nat.cast_succ]
      linarith only [h₂,h₆]
    · rw [hc,Nat.cast_succ]
      linarith only [h₃,h₇]
    · intro h
      rw [Nat.cast_succ,add_mul,one_mul]
      exact NarrowTest.join hd (h₈ h) (h₄ h)

theorem supply (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, NarrowTest.Control N d →
      ∃ A D, NarrowTest.Stock N (2*d+5) (ell N/8192) A D ∧ (∀ a ∈ A, productBox N a) ∧
        (∀ p ∈ D, primeBox N p) := by
  filter_upwards [intervals,lengths,grow.eventually (eventually_ge_atTop 128),
    power 2 (4096^2),primes_in_box d] with N hg hj hl hs hp
  intro hc
  obtain ⟨j,hj,hk,hj'⟩ := hj
  obtain ⟨A,ha,_,hlow,hup,hf⟩ := stack hg hl hs d j hj
  obtain ⟨D,hd,hpbox,hy,hD⟩ := hp hc
  have hx : 0 < L N := by linarith
  refine ⟨A,D,⟨ha.1,hd,?_,?_,?_,hD⟩,ha.2,hpbox⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    have hh := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) j)
    have hv := mul_le_mul_of_nonneg_left hj' (show 0 ≤ (D.card:ℝ) * L N by positivity)
    linarith only [hh,hv,hup]
  · linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) N),hlow]
  · intro q _ χ hq
    apply (hf hc q χ hq).trans
    have hh : (j:ℝ) ≤ L N := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hr : 0 ≤ root N := Real.sqrt_nonneg _
    unfold err
    rw [show 2*d+5=2*d+4+1 by omega,pow_succ _ (2*d+4)]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hr (pow_nonneg hx.le (2*d+4)))]

end
end ManyLayers
