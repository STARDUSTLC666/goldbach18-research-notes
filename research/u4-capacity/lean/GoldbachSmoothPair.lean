import GoldbachSample

/-!
# Multiplying sampled blocks without a power of the logarithm in the error
-/

namespace SmoothStock
open Filter Finset Real PrimeBand PrimeTest PrimeLayer PrimePair ShortStock
  TwistLevels TwistMask SwapAveraging ResidueSwap RestrictedStock ManyLayers
  SmoothWindow
open scoped Classical
noncomputable section

def rate (N : ℕ) (K : ℝ) := (2048+K^2)*root N
def budget (N : ℕ) (K : ℝ) := ell N * rate N K

theorem product {N : ℕ} {K : ℝ} {U : ℕ → Prop} {x y : ℝ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hs : 32*x < y) (he : 4096*x*y = N) (hl : 0 < L N)
    (hb : y ≤ root N*L N) (hK : 1 ≤ K) (hh : Every N U K)
    (hxx : root N ≤ x^2) (hyy : root N ≤ y^2) :
    ∃ A ⊆ products x y, (N:ℝ) ≤ 64*A.card*L N^2 ∧ A.card*L N^2 ≤ 16*(N:ℝ) ∧
      Flat U (rate N K) A := by
  have h₁ : 32*x ≤ N := by nlinarith
  have h₂ : 32*y ≤ N := by nlinarith
  obtain ⟨S,hS,hs₁,hs₂,hs₃⟩ := hh x (by linarith) hxx h₁
  obtain ⟨T,hT,ht₁,ht₂,ht₃⟩ := hh y (by linarith) hyy h₂
  have hsub : S ×ˢ T ⊆ block x ×ˢ block y :=
    fun _ h => mem_product.mpr ⟨hS (mem_product.mp h).1,hT (mem_product.mp h).2⟩
  have hi : Set.InjOn PrimePair.mul ↑(S ×ˢ T) :=
    (unique hx hy hs).mono (show (↑(S ×ˢ T) : Set (ℕ × ℕ)) ⊆ _ from hsub)
  let A := (S ×ˢ T).image PrimePair.mul
  have hc : (A.card:ℝ) = S.card*(T.card:ℝ) := by
    rw [show A=(S ×ˢ T).image PrimePair.mul by rfl,card_image_of_injOn hi,card_product,Nat.cast_mul]
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  refine ⟨A,image_mono PrimePair.mul hsub,?_,?_,?_⟩
  · rw [hc]
    linarith only [he,mul_le_mul hs₁ ht₁ (by linarith) (by positivity)]
  · rw [hc]
    linarith only [he,mul_le_mul hs₂ ht₂ (by positivity) (by linarith)]
  intro q _ χ hq
  have hχ : test χ A = test χ S * test χ T := by
    unfold test A
    rw [sum_image hi,sum_product,sum_mul_sum]
    simp only [PrimePair.mul,Nat.cast_mul,map_mul]
  rw [hχ,show (A.card:ℂ) = S.card*(T.card:ℂ) by exact_mod_cast hc]
  unfold rate
  split
  next ht =>
    have hb₁ : (S.card:ℝ) ≤ 256*root N := by
      apply le_of_mul_le_mul_right _ hl
      linarith only [hs₂,hb,hs,hx]
    have hb₂ : (T.card:ℝ) ≤ 256*root N := by
      apply le_of_mul_le_mul_right _ hl
      linarith only [ht₂,hb]
    have hm : ‖test χ S‖ ≤ 256*root N := by
      refine (norm_sum_le _ _).trans ?_
      simpa using (sum_le_sum (s:=S) (fun p _ => χ.norm_le_one (p : ZMod q))).trans
        (show (∑ _p ∈ S, (1:ℝ)) ≤ 256*root N by simpa using hb₁)
    have h₃ := mul_le_mul hm ((ht₃ q χ hq).1 ht) (norm_nonneg _) (by positivity)
    have h₄ := mul_le_mul ((hs₃ q χ hq).1 ht) hb₂ (by positivity) (by norm_num)
    rw [show test χ S * test χ T - (S.card:ℂ)*T.card =
      test χ S*(test χ T-T.card) + (test χ S-S.card)*T.card by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    linarith only [h₃,h₄,mul_nonneg (sq_nonneg K) hr]
  next ht =>
    rw [sub_zero,norm_mul]
    have hp : 0 < K := by linarith
    have hv : √x*√y ≤ root N := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith only [mul_le_mul ((hs₃ q χ hq).2 ht) ((ht₃ q χ hq).2 ht)
      (norm_nonneg _) (by positivity),mul_le_mul_of_nonneg_left hv (sq_nonneg K),hr]

theorem primes {N : ℕ} {K : ℝ} {U : ℕ → Prop}
    (hr : 4096 ≤ root N) (hK : 1 ≤ K) (hh : Every N U K) :
    ∃ D ⊆ original N, (∀ p ∈ D, primeBox N p) ∧
      (N:ℝ) ≤ 8*D.card*L N ∧ Flat U (rate N K) D := by
  let x := (N:ℝ)/64
  have hb : root N ≤ x := by
    have ht : root N ^ 2 = (N:ℝ) := sq_sqrt (Nat.cast_nonneg _)
    unfold x
    nlinarith
  have hx : 1 ≤ x := by linarith
  have he : x*64 = N := by unfold x; ring
  have hv : 32*x < N := by linarith
  obtain ⟨D,hd,hm,_,h⟩ := hh x (by linarith) (hb.trans (le_self_pow₀ hx (by decide))) hv.le
  refine ⟨D,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨_,hu,hp'⟩ := (PrimeTest.mem hx).mp (hd hp)
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp'.one_lt,by exact_mod_cast hu.trans_lt hv⟩,hp'⟩
  · intro p hp
    obtain ⟨ht,hu,_⟩ := (PrimeTest.mem hx).mp (hd hp)
    exact ⟨by exact_mod_cast (show (N:ℝ) < 64*p by linarith),
      by exact_mod_cast (show 2*(p:ℝ) ≤ N by linarith)⟩
  · linarith
  intro q _ χ hq
  unfold rate
  have hp : 0 < root N := by linarith
  split
  next ht =>
    linarith only [(h q χ hq).1 ht,mul_nonneg (sq_nonneg K) hp.le,hr]
  next ht =>
    rw [sub_zero]
    exact ((h q χ hq).2 ht).trans (mul_le_mul (by nlinarith : K ≤ 2048+K^2)
      (Real.sqrt_le_sqrt (by linarith)) (by positivity) (by positivity))

end
end SmoothStock
