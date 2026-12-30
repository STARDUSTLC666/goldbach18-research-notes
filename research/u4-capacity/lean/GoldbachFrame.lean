import GoldbachNarrow

/-!
# Stock in fixed intervals

Keep the prime and product support of the construction, including a
separation of the two prime factors of every product.
-/

namespace ShortStock
open Filter Finset Real RoundApply RoundTests TwistMask TwistBoost TwistLevels TwistStats
  SwapAveraging PairedBound PairedAsymptotic CharacterTransfer SemiprimeReduction ResidueSwap
  PrimeTest PrimePair PrimeLayer NarrowTest
open scoped Classical
noncomputable section

def primeBox (N p : ℕ) : Prop := N < 64*p ∧ 2*p ≤ N

def productBox (N n : ℕ) : Prop :=
  N < 4096*n ∧ 4*n ≤ N ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u*v = n ∧
    (v:ℝ) ≤ 32*root N*L N

theorem interval_product {N : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : 32*x < y) (he : 4096*x*y = N) (hb : y ≤ root N*L N)
    {n : ℕ} (hn : n ∈ products x y) : productBox N n := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hq,hlt,_⟩ := order hx hy hs ht
  obtain ⟨h₁,h₂,_⟩ := (PrimeTest.mem hx).mp (mem_product.mp ht).1
  obtain ⟨h₃,h₄,_⟩ := (PrimeTest.mem hy).mp (mem_product.mp ht).2
  have ha := mul_lt_mul_of_pos_right h₁ (by linarith : 0 < y)
  have hc := mul_lt_mul_of_pos_left h₃ (by linarith : (0:ℝ) < t.1)
  have hd := mul_le_mul h₂ h₄ (by positivity) (by linarith)
  refine ⟨?_,?_,t.1,t.2,hp,hq,hlt,rfl,by linarith⟩
  · unfold PrimePair.mul
    exact_mod_cast (show (N:ℝ) < 4096*((t.1:ℝ)*t.2) by linarith only [he,ha,hc])
  · unfold PrimePair.mul
    exact_mod_cast (show 4*((t.1:ℝ)*t.2) ≤ (N:ℝ) by linarith only [he,hd])

def confined (N : ℕ) (A : Finset ℕ) :=
  regular N A ∧ ∀ a ∈ A, productBox N a

theorem primes_in_box (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, NarrowTest.Control N d → ∃ D ⊆ original N, (∀ p ∈ D, primeBox N p) ∧
      (N:ℝ) ≤ 8*D.card*L N ∧ flat (bound N) (err N (2*d+5)) D := by
  have hg : Tendsto (fun N : ℕ => (N:ℝ)/64) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (by norm_num)
  filter_upwards [hg.eventually TwistLevels.interval,hg.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 2)] with N hi hx hl
  intro h
  let x := (N:ℝ)/64
  change 1 ≤ x at hx
  have he : x*64 = N := by unfold x; ring
  have hh : 32*x < N := by linarith
  refine ⟨block x,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨_,hu,hp'⟩ := (PrimeTest.mem hx).mp hp
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp'.one_lt,by exact_mod_cast hu.trans_lt hh⟩,hp'⟩
  · intro p hp
    obtain ⟨ht,hu,_⟩ := (PrimeTest.mem hx).mp hp
    exact ⟨by exact_mod_cast (show (N:ℝ) < 64*p by linarith),
      by exact_mod_cast (show 2*(p:ℝ) ≤ N by linarith)⟩
  · linarith only [PrimeTest.lower hx hh.le hi,he]
  intro q _ χ hq
  have hs : 1 ≤ root N := Real.one_le_sqrt.mpr (by linarith)
  have hp : 1 ≤ L N := by linarith
  unfold err
  split
  next hc =>
    subst χ
    refine (main_term (hq.trans (min_le_left _ _)) hx).trans ?_
    have hw : 2 * L N ≤ L N ^ (2*d+5) := by
      exact (show 2*L N ≤ L N^2 by nlinarith).trans (pow_le_pow_right₀ hp (by omega))
    exact hw.trans (le_mul_of_one_le_left (by positivity) hs)
  next hc =>
    rw [sub_zero]
    exact (h x hx hh.le q χ hq hc).trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith))
      (pow_le_pow_right₀ hp (by omega)) (by positivity) (Real.sqrt_nonneg _))

theorem layer_in_box {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, confined N A ∧
      (∀ n ∈ A, a*root N < n.minFac ∧ (n.minFac:ℝ) < r*root N) ∧
      ((N:ℝ) ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(N:ℝ) ∧
      (NarrowTest.Control N d → flat (bound N) (err N (2*d+4)) A) := by
  let b := 1 + r⁻¹
  let a := (4096*b)⁻¹
  have hb : 1 ≤ b := by unfold b; exact le_add_of_nonneg_right (by positivity)
  have hb' : 0 < b := by linarith
  have ha : 0 < a := by unfold a; positivity
  have he : 4096*a*b = 1 := by unfold a; field_simp
  have hs : 32*a < b := by
    have hh := mul_le_mul_of_nonneg_left hb ha.le
    nlinarith
  have ht : 32*a < r := by
    have hh : b*r = r+1 := by unfold b; field_simp
    exact lt_of_mul_lt_mul_right (by linarith only [he,hh,hr] : 32*a*b < r*b) hb'.le
  refine ⟨a,ha,?_⟩
  filter_upwards [PrimeLayer.interval a ha,PrimeLayer.interval b hb',grow.eventually (eventually_ge_atTop 128),
    grow.eventually (eventually_ge_atTop b),roots.eventually (eventually_gt_atTop 0)]
    with N hx hy hl hv hp
  have hL : 0 < L N := by linarith
  have hxy : 32*(a*root N) < b*root N := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hs hp
  have hN : 4096*(a*root N)*(b*root N) = N := by
    rw [show 4096*(a*root N)*(b*root N) = 4096*a*b*(root N)^2 by ring,he,one_mul]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  let A := products (a*root N) (b*root N)
  have h₁ (n : ℕ) (hn : n ∈ A) := props hx.1 hy.1 hxy hN hn
  have hu : b * root N ≤ root N * L N := by
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left hv hp.le
  refine ⟨A,⟨fun n hn => (h₁ n hn).1,fun _ hn => interval_product hx.1 hy.1 hxy hN hu hn⟩,?_,?_,?_,NarrowTest.uniform hx.1 hy.1 hxy hN hl hu⟩
  · intro n hn
    refine ⟨(h₁ n hn).2.1,(h₁ n hn).2.2.trans_lt ?_⟩
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right ht hp
  · unfold A
    rw [size hx.1 hy.1 hxy,Nat.cast_mul]
    have hm := mul_le_mul hx.2.1 hy.2.1 (by positivity) (by positivity)
    linarith only [hm,hN]
  · unfold A
    rw [size hx.1 hy.1 hxy,Nat.cast_mul]
    have hm := mul_le_mul hx.2.2 hy.2.2 (by positivity) (by positivity)
    linarith only [hm,hN]

theorem union_in_box (d j : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, confined N A ∧
      (∀ n ∈ A, (n.minFac:ℝ) < r*root N) ∧
      ((j:ℝ)*N ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(j:ℝ)*N ∧
      (NarrowTest.Control N d → flat (bound N) (j*err N (2*d+4)) A) := by
  induction j generalizing r with
  | zero =>
    filter_upwards with N
    refine ⟨∅,by simp [confined,regular],by simp,by simp,by simp,?_⟩
    intro _ q _ χ _
    simp [test]
  | succ j ih =>
    obtain ⟨a,ha,h⟩ := layer_in_box hr d
    filter_upwards [h,ih ha] with N hu hv
    obtain ⟨S,hs,h₁,h₂,h₃,h₄⟩ := hu
    obtain ⟨T,ht,h₅,h₆,h₇,h₈⟩ := hv
    have hd : Disjoint T S :=
      disjoint_left.mpr fun n hn hn' => (h₅ n hn).not_ge (h₁ n hn').1.le
    have hc : ((T ∪ S).card:ℝ) = T.card + (S.card:ℝ) := by
      rw [card_union_of_disjoint hd,Nat.cast_add]
    have hbound : a*root N ≤ r*root N ∨ S = ∅ := by
      rcases S.eq_empty_or_nonempty with hh|⟨n,hn⟩
      · exact Or.inr hh
      exact Or.inl ((h₁ n hn).1.trans (h₁ n hn).2).le
    refine ⟨T ∪ S,?_,?_,?_,?_,?_⟩
    · exact ⟨fun n hn => (mem_union.mp hn).elim (ht.1 n) (hs.1 n),
        fun n hn => (mem_union.mp hn).elim (ht.2 n) (hs.2 n)⟩
    · intro n hn
      rcases mem_union.mp hn with h|h
      · rcases hbound with hb|hb
        · exact (h₅ n h).trans_le hb
        · have hpos : (0:ℝ) < N := by
            have hh := (ht.1 n h).2.1
            exact_mod_cast (by omega : 0 < N)
          rw [hb,card_empty,Nat.cast_zero] at h₂
          linarith
      exact (h₁ n h).2
    · rw [hc,Nat.cast_succ]
      linarith only [h₂,h₆]
    · rw [hc,Nat.cast_succ]
      linarith only [h₃,h₇]
    · intro h
      rw [Nat.cast_succ,add_mul,one_mul]
      exact NarrowTest.join hd (h₈ h) (h₄ h)

theorem supply_in_box (d : ℕ) (k : ℝ) :
    ∀ᶠ N : ℕ in atTop, NarrowTest.Control N d →
      ∃ A D, NarrowTest.Stock N (2*d+5) k A D ∧ (∀ a ∈ A, productBox N a) ∧
        (∀ p ∈ D, primeBox N p) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (64*k)
  filter_upwards [union_in_box d j (by norm_num : (0:ℝ)<1),primes_in_box d,
    grow.eventually (eventually_ge_atTop (128*(j:ℝ)+1))] with N h hp hl
  intro hc
  obtain ⟨A,ha,_,hlow,hup,hf⟩ := h
  obtain ⟨D,hd,hpbox,hy,hD⟩ := hp hc
  have hx : 0 < L N := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨A,D,⟨ha.1,hd,?_,?_,?_,hD⟩,ha.2,hpbox⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    have hh := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) j)
    have hv := mul_le_mul_of_nonneg_left (show 128*(j:ℝ) ≤ L N by linarith)
      (show 0 ≤ (D.card:ℝ) * L N by positivity)
    linarith only [hh,hv,hup]
  · linarith only [mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg (α:=ℝ) N),hlow]
  · intro q _ χ hq
    apply (hf hc q χ hq).trans
    have hh : (j:ℝ) ≤ L N := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hr : 0 ≤ root N := Real.sqrt_nonneg _
    unfold err
    rw [show 2*d+5=2*d+4+1 by omega,pow_succ _ (2*d+4)]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hr (pow_nonneg hx.le (2*d+4)))]

end
end ShortStock
