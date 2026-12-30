import GoldbachSmoothPair

/-!
# Disjoint products of sampled prime blocks
-/

namespace SmoothStock
open Filter Finset Real PrimeBand PrimeTest PrimeLayer PrimePair ShortStock
  TwistLevels TwistMask SwapAveraging ResidueSwap RestrictedStock ManyLayers
  SmoothWindow
open scoped Classical
noncomputable section

theorem layer {N : ℕ} (hg : regularBlocks N)
    (hl : 128 ≤ L N) (hs : 4096^2*L N^2 ≤ root N) {U : ℕ → Prop} {K : ℝ} (hK : 1 ≤ K) (h : Every N U K)
    {b : ℝ} (hb : 1 ≤ b) (hv : b ≤ L N) :
    ∃ A : Finset ℕ, confined N A ∧
      (∀ n ∈ A, root N < 4096*b*n.minFac ∧ 128*b*n.minFac ≤ root N) ∧
      ((N:ℝ) ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(N:ℝ) ∧
      Flat U (rate N K) A := by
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
  obtain ⟨hx',_,_⟩ := hg x hx hx₂ (by linarith)
  obtain ⟨hy',_,_⟩ := hg y hy hy₂ hy₃
  have heq : 4096*x*y = N := by
    rw [show 4096*x*y = x*(4096*b)*root N by unfold y; ring,he,← sq]
    exact sq_sqrt (Nat.cast_nonneg _)
  have hy₄ : y ≤ root N * L N := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hv hr.le
  obtain ⟨A,hA,low,high,hf⟩ := SmoothStock.product hx' hy' hx₃ heq hl' hy₄ hK h hx₂ hy₂
  refine ⟨A,⟨fun n hn => (props hx' hy' hx₃ heq (hA hn)).1,
    fun n hn => interval_product hx' hy' hx₃ heq hy₄ (hA hn)⟩,?_,low,high,hf⟩
  intro n hn
  obtain ⟨_,hn₁,hn₂⟩ := props hx' hy' hx₃ heq (hA hn)
  constructor
  · linarith only [he,mul_lt_mul_of_pos_left hn₁ hb']
  · linarith only [he,mul_le_mul_of_nonneg_left hn₂ hb'.le]

theorem pool {N : ℕ} (hg : regularBlocks N)
    (hl : 128 ≤ L N) (hs : 4096^2*L N^2 ≤ root N) (j : ℕ) {U : ℕ → Prop} {K : ℝ}
    (hK : 1 ≤ K) (h : Every N U K)
    (hv : (64:ℝ)^j ≤ L N) :
    ∃ A : Finset ℕ, confined N A ∧
      (∀ n ∈ A, root N < 128*(64:ℝ)^j*n.minFac) ∧
      ((j:ℝ)*N ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(j:ℝ)*N ∧
      Flat U (j*rate N K) A := by
  induction j with
  | zero =>
    refine ⟨∅,by simp [confined,regular],by simp,by simp,by simp,?_⟩
    intro q _ χ _
    simp [test]
  | succ j ih =>
    have hv' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64)
      (Nat.le_succ j)).trans hv
    obtain ⟨S,hs,h₁,h₂,h₃,h₄⟩ := layer hg hl hs hK h (one_le_pow₀ (by norm_num)) hv'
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
    · rw [Nat.cast_succ,add_mul,one_mul]
      exact RestrictedStock.join hd h₈ h₄

theorem supply :
    ∀ᶠ N : ℕ in atTop, ∀ (U : ℕ → Prop) (K : ℝ), 1 ≤ K →
      Every N U K →
      ∃ A D, Supply N U (budget N K) A D ∧
        (∀ n ∈ A, productBox N n) ∧ (∀ p ∈ D, primeBox N p) ∧ A.card*L N^2 ≤ 16*ell N*N := by
  filter_upwards [intervals,lengths,grow.eventually (eventually_ge_atTop 128),
    power 2 (4096^2),roots.eventually (eventually_ge_atTop 4096),grow₂.eventually (eventually_ge_atTop 1)]
    with N hg hj hl hs hp he
  intro U K hK hc
  obtain ⟨j,hj,hk,hj'⟩ := hj
  obtain ⟨A,ha,_,hlow,hup,hf⟩ := pool hg hl hs j hK hc hj
  obtain ⟨D,hd,hpbox,hy,hD⟩ := SmoothStock.primes hp hK hc
  have hx : 0 < L N := by linarith
  have hr : 0 ≤ rate N K := by unfold rate root; positivity
  refine ⟨A,D,⟨ha.1,hd,?_,?_,?_,?_⟩,ha.2,hpbox,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    have hh := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) j)
    have hv := mul_le_mul_of_nonneg_left hj' (show 0 ≤ (D.card:ℝ) * L N by positivity)
    linarith only [hh,hv,hup]
  · linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) N),hlow]
  · intro q _ χ hq
    exact (hf q χ hq).trans (mul_le_mul_of_nonneg_right (NarrowLayers.depth hj) hr)
  · intro q _ χ hq
    exact (hD q χ hq).trans (le_mul_of_one_le_left hr he)
  · linarith only [hup,mul_le_mul_of_nonneg_right (NarrowLayers.depth hj)
      (Nat.cast_nonneg (α:=ℝ) N)]

end
end SmoothStock
