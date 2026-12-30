import GoldbachLocal

/-!
# Character estimates only on the required moduli
-/

namespace RestrictedStock
open Filter Finset Real RoundApply RoundTests TwistMask TwistLevels LocalStrip
  SwapAveraging PairedBound CharacterTransfer ResidueSwap ShortStock
  PrimeTest PrimePair PrimeLayer PrimeBand
open scoped Classical
noncomputable section

def Flat (U : ℕ → Prop) (E : ℝ) (A : Finset ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), U q →
    ‖test χ A - (if χ = 1 then (A.card:ℂ) else 0)‖ ≤ E

def Close (U : ℕ → Prop) (E : ℝ) (A D : Finset ℕ) (w v : ℕ → ℝ) :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), U q →
    ‖weighted χ A w - weighted χ D v‖ ≤ E

def rate (N a : ℕ) (K : ℝ) := (128 + K^2) * err N (2*a+2)

structure Supply (N : ℕ) (U : ℕ → Prop) (E : ℝ) (A D : Finset ℕ) : Prop where
  products : ∀ a ∈ A, 2 ≤ a ∧ 2*a < N ∧ ¬a.Prime
  primes : D ⊆ original N
  compare : A.card ≤ D.card
  large : (ell N/8192)*N ≤ A.card*L N^2
  left : Flat U E A
  right : Flat U E D

theorem base {N : ℕ} {U : ℕ → Prop} {E : ℝ} {A D : Finset ℕ}
    (h : Supply N U E A D) :
    ∃ v : ℝ, v ∈ Set.Icc (0:ℝ) 1 ∧
      Close U (2*E) A D (fun _ => 1) (fun _ => v) := by
  let v := (A.card:ℝ)/D.card
  have hl : 0 ≤ v := by unfold v; positivity
  have hu : v ≤ 1 := (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.compare)
    (Nat.cast_nonneg D.card : (0:ℝ) ≤ D.card)).trans (div_self_le_one _)
  have hv : v*D.card = A.card := by
    by_cases hd : D.card = 0
    · have ha := Nat.eq_zero_of_le_zero (h.compare.trans_eq hd)
      simp [hd,ha]
    · exact div_mul_cancel₀ _ (by exact_mod_cast hd)
  refine ⟨v,⟨hl,hu⟩,?_⟩
  intro q _ χ hq
  have hh := h.left q χ hq
  have hh' := h.right q χ hq
  have hlow : ‖(v:ℂ) * (test χ D - if χ = 1 then (D.card:ℂ) else 0)‖ ≤ E := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hh'
  have hv' : (v:ℂ)*(if χ = 1 then (D.card:ℂ) else 0) =
      if χ = 1 then (A.card:ℂ) else 0 := by
    split
    · exact_mod_cast hv
    · exact mul_zero _
  rw [mul_sub,hv',norm_sub_rev] at hlow
  have he := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh hlow)
  unfold weighted
  simp only [Complex.ofReal_one,one_mul,← mul_sum,two_mul]
  exact he

theorem join {U : ℕ → Prop} {B C : ℝ} {S T : Finset ℕ} (hd : Disjoint S T)
    (hs : Flat U B S) (ht : Flat U C T) :
    Flat U (B+C) (S ∪ T) := by
  intro q _ χ hq
  have h₁ := hs q χ hq
  have h₂ := ht q χ hq
  unfold test at *
  rw [sum_union hd,card_union_of_disjoint hd,Nat.cast_add]
  have h₀ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_comm] at h₀
  split <;> rename_i h <;> simpa [h] using h₀

theorem uniform {N a : ℕ} {U : ℕ → Prop} {K : ℝ} {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y)
    (he : 4096*x*y = N) (hl : 128 ≤ L N) (hb : y ≤ root N * L N)
    (hxx : root N ≤ x^2) (hyy : root N ≤ y^2) (hK : 1 ≤ K)
    (hU : ∀ q, U q → (q:ℝ) ≤ N) (hc : Quiet N a U K) :
    Flat U (rate N a K) (products x y) := by
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have h₁ : 32*x ≤ N := by nlinarith
  have h₂ : 32*y ≤ N := by nlinarith
  have hL : 1 ≤ L N := by linarith
  intro q _ χ hq
  rw [factor hx hy hs,size hx hy hs,Nat.cast_mul]
  have hkp : 0 < K := zero_lt_one.trans_le hK
  unfold rate err
  split
  next ht =>
    subst χ
    let ψ := (1 : DirichletCharacter ℂ q)
    let mainA := ((block x).card:ℂ)
    let b := ((block y).card:ℂ)
    have htx : ‖test ψ (block x)‖ ≤ 32*x := by
      refine (norm_sum_le _ _).trans ?_
      have hv := sum_le_sum (s:=block x) (fun (p : ℕ) _ => ψ.norm_le_one (p : ZMod q))
      simpa using hv.trans (by simpa using short hx : (∑ _p ∈ block x, (1:ℝ)) ≤ 32*x)
    have hty : ‖b‖ ≤ 32*y := by unfold b; rw [Complex.norm_natCast]; exact short hy
    have hA := mul_le_mul htx (main_term (hU _ hq) hy) (norm_nonneg _) (by positivity)
    have hB := mul_le_mul (main_term (hU _ hq) hx) hty (norm_nonneg _) (by positivity)
    change ‖test ψ (block x)*test ψ (block y) - mainA*b‖ ≤ _
    rw [show test ψ (block x)*test ψ (block y) - mainA*b =
      test ψ (block x)*(test ψ (block y)-b) + (test ψ (block x)-mainA)*b by ring]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans hA)
      ((norm_mul_le _ _).trans hB)).trans ?_)
    have hp : 128*L N^2 ≤ (128+K^2)*L N^(2*a+2) :=
      mul_le_mul (by linarith [sq_nonneg K]) (pow_le_pow_right₀ hL (by omega))
        (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hp hr,mul_le_mul_of_nonneg_right hb (show 0 ≤ L N by linarith),
      mul_le_mul_of_nonneg_right (show x ≤ y by linarith) (show 0 ≤ L N by linarith)]
  next ht =>
    rw [sub_zero]
    refine (norm_mul_le _ _).trans ((mul_le_mul (hc q χ hq ht x hx hxx h₁)
      (hc q χ hq ht y hy hyy h₂) (norm_nonneg _) (by positivity)).trans ?_)
    have hp : √x*√y ≤ root N := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 128) : K^2 ≤ 128+K^2) hp (by positivity) (by positivity))
        (show 0 ≤ L N^(2*a+2) by positivity)
    rw [show 2*a+2=(a+1)*2 by omega,pow_mul] at h ⊢
    linarith only [h]

theorem prime_source :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ) (U : ℕ → Prop) (K : ℝ), 1 ≤ K →
      (∀ q, U q → (q:ℝ) ≤ N) → Quiet N a U K → ∃ D ⊆ original N, (∀ p ∈ D, primeBox N p) ∧
      (N:ℝ) ≤ 8*D.card*L N ∧ Flat U (rate N a K) D := by
  have hg : Tendsto (fun N : ℕ => (N:ℝ)/64) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (by norm_num)
  filter_upwards [hg.eventually TwistLevels.interval,hg.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 2),roots.eventually (eventually_ge_atTop 4096)] with N hi hx hl hr
  intro a U K hK hU h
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
  have hkp : 0 < K := zero_lt_one.trans_le hK
  unfold rate err
  split
  next hc =>
    subst χ
    refine (main_term (hU _ hq) hx).trans ?_
    have hw : 2 * L N ≤ L N ^ (2*a+2) := by
      exact (show 2*L N ≤ L N^2 by nlinarith).trans (pow_le_pow_right₀ hp (by omega))
    exact (hw.trans (le_mul_of_one_le_left (by positivity) hs)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg K]))
  next hc =>
    rw [sub_zero]
    have hs' : root N ≤ x^2 := by
      have h₀ : root N ≤ x := by
        have hh := mul_le_mul_of_nonneg_right hr (zero_le_one.trans hs)
        have hid : root N * root N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
        linarith
      exact h₀.trans (le_self_pow₀ hx (by decide))
    have huv : √x ≤ root N := Real.sqrt_le_sqrt (by linarith)
    have h' : K ≤ 128+K^2 := by nlinarith
    exact (h q χ hq hc x hx hs' hh.le).trans ((mul_le_mul (mul_le_mul h' huv
      (by positivity) (by positivity)) (pow_le_pow_right₀ hp (show a+1 ≤ 2*a+2 by omega)) (by positivity)
      (by positivity)).trans_eq (by ring))

end
end RestrictedStock
