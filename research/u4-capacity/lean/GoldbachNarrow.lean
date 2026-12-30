import GoldbachEdge

/-!
# Restrict the inverse theorem to moduli just above the square root

The stock construction from GoldbachInverse is specialized to a smaller
character family. The first two moments and all amplified tests fit in it.
-/

namespace NarrowTest
open Filter Finset Real RoundApply RoundTests TwistMask TwistBoost TwistLevels TwistStats
  SwapAveraging PairedBound PairedAsymptotic CharacterTransfer SemiprimeReduction ResidueSwap
open scoped Classical
noncomputable section

def bound (N : ℕ) : ℝ := min (N:ℝ) (EdgeLevel.limit N)

theorem first {N : ℕ} {P A : Finset ℕ} {Q L E : ℝ}
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ Q) (hP : band N L P)
    (hf : flat Q E A) (he : E ≤ (A.card:ℝ)/L^2) (p : ℕ) (hp : p ∈ P) :
    (A.card:ℝ)/(64*L) ≤ mass A (hit N p) ∧ mass A (hit N p) ≤ 3*A.card/L := by
  have h₀ : 0 < L := by linarith
  obtain ⟨hpr,hc,h₁,h₂⟩ := hP p hp
  have : NeZero p := ⟨hpr.ne_zero⟩
  obtain ⟨hb,hu⟩ := phi_bounds (by linarith : 2 ≤ L) hpr h₁ h₂
  obtain ⟨hm,hM⟩ := abs_le.mp (count hc hf (h₂.trans (by nlinarith)))
  have hv := div_le_div_of_nonneg_left (Nat.cast_nonneg A.card) (by positivity : 0 < L/2) hb
  have hw := div_le_div_of_nonneg_left (Nat.cast_nonneg A.card) (by linarith : (0:ℝ) < p.totient) hu
  have hE : E ≤ A.card/(64*L) :=
    he.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith))
  simp only [div_eq_mul_inv,mul_inv,inv_inv] at hw hv hm hM hE ⊢
  constructor
  · linarith only [hm,hE,hw]
  · linarith only [hM,hE,hv,show 0 ≤ (A.card:ℝ)*L⁻¹ by positivity]

theorem second {N : ℕ} {P A : Finset ℕ} {Q L E : ℝ}
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ Q) (hP : band N L P)
    (hf : flat Q E A) (he : E ≤ (A.card:ℝ)/L^2)
    (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
    (∑ a ∈ A, hit N p a * hit N q a) ≤
      (if q=p then 3*(A.card:ℝ)/L else 0) + 5*A.card/L^2 := by
  have h₀ : 0 < L := by linarith
  by_cases h : q = p
  · subst q
    have hh : (∑ a ∈ A, hit N p a * hit N p a) = mass A (hit N p) := by
      refine sum_congr rfl fun a _ => ?_
      unfold hit
      split <;> simp
    rw [hh,ite_eq_left rfl]
    exact le_add_of_le_of_nonneg (first hl hn hP hf he p hp).2 (by positivity)
  obtain ⟨hpp,hcp,hp₁,hp₂⟩ := hP p hp
  obtain ⟨hqq,hcq,hq₁,hq₂⟩ := hP q hq
  have hc := (Nat.coprime_primes hpp hqq).mpr (Ne.symm h)
  have : NeZero (p*q) := ⟨(Nat.mul_pos hpp.pos hqq.pos).ne'⟩
  have hle : ((p*q:ℕ):ℝ) ≤ Q := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hp₂ hq₂ (by positivity) (by positivity)).trans (by rwa [← sq])
  have hh := (abs_le.mp (count (Nat.coprime_mul_iff_right.mpr ⟨hcp,hcq⟩) hf hle)).2
  have hb : L/2*(L/2) ≤ ((p*q).totient:ℝ) := by
    rw [Nat.totient_mul hc,Nat.cast_mul]
    exact mul_le_mul (phi_bounds (by linarith : 2 ≤ L) hpp hp₁ hp₂).1
      (phi_bounds (by linarith : 2 ≤ L) hqq hq₁ hq₂).1 (by positivity) (by positivity)
  have hh' := div_le_div_of_nonneg_left (Nat.cast_nonneg A.card) (by positivity : 0 < L/2*(L/2)) hb
  simp only [pair hc,ite_eq_right h,zero_add]
  change mass A (hit N (p*q)) ≤ _
  simp only [div_eq_mul_inv,mul_inv,inv_inv,← inv_pow] at hh hh' he ⊢
  linarith only [hh,hh',he]

theorem mean {N : ℕ} {P A : Finset ℕ} {Q L E : ℝ} (hp : 0 < P.card)
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ Q) (hP : band N L P)
    (hf : flat Q E A) (he : E ≤ (A.card:ℝ)/L^2) :
    (A.card:ℝ)/(64*L) ≤ ∑ a ∈ A, avg N P a := by
  have h := sum_le_sum (fun p hp => (first hl hn hP hf he p hp).1)
  unfold avg
  rw [← Finset.sum_div,le_div_iff₀ (by positivity : (0:ℝ) < P.card),sum_comm,mul_comm]
  rwa [sum_const,nsmul_eq_mul] at h

theorem square {N : ℕ} {P A : Finset ℕ} {Q L E : ℝ} (hp : 0 < P.card)
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ Q) (hP : band N L P)
    (hf : flat Q E A) (he : E ≤ (A.card:ℝ)/L^2) :
    (∑ a ∈ A, (avg N P a)^2) ≤ 3*A.card/L/P.card + 5*A.card/L^2 := by
  have row (p : ℕ) (h : p ∈ P) : (∑ q ∈ P, ∑ a ∈ A, hit N p a * hit N q a) ≤
      3*(A.card:ℝ)/L + P.card * (5*A.card/L^2) := by
    have hv := sum_le_sum (second hl hn hP hf he p h)
    rwa [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left h] at hv
  have hh := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at hh
  have ha : (∑ a ∈ A, (avg N P a)^2) =
      (∑ p ∈ P, ∑ q ∈ P, ∑ a ∈ A, hit N p a * hit N q a) / (P.card:ℝ)^2 := by
    unfold avg
    simp_rw [div_pow,← Finset.sum_div]
    congr 1
    simp_rw [sq,Finset.sum_mul_sum]
    rw [sum_comm (s:=A)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [ha,div_le_iff₀ (by positivity : 0 < (P.card:ℝ)^2)]
  exact hh.trans_eq (by field_simp)

theorem lower {N : ℕ} {P A : Finset ℕ} {Q L E : ℝ} {t : ℕ}
    (hp : 2048*(4:ℝ)^t ≤ P.card) (hl : 2048*(4:ℝ)^t ≤ L)
    (hn : (32*L)^2 ≤ Q) (hP : band N L P)
    (hf : flat Q E A) (he : E ≤ (A.card:ℝ)/L^2) :
    (4:ℝ)^t*A.card/(128*L) ≤ mass A (fun n => boost t (avg N P n)) := by
  have hv : 0 < P.card := by exact_mod_cast (show (0:ℝ) < P.card from lt_of_lt_of_le (by positivity) hp)
  have h₀ : 64 ≤ L := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=t)]
  have hh := mul_le_mul_of_nonneg_left (mean hv h₀ hn hP hf he) (show (0:ℝ) ≤ 4^t by positivity)
  have hw := (mul_le_mul_of_nonneg_left (square hv h₀ hn hP hf he) (sq_nonneg ((4:ℝ)^t))).trans
    (TwistYield.loss (by positivity) (Nat.cast_nonneg _) hp hl)
  have h := sum_le_sum (s:=A) (fun a _ => (bounds t (avg_bounds N P a)).2.2)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at h
  unfold mass
  simp only [div_eq_mul_inv,mul_inv] at hh hw ⊢
  linarith only [hh,hw,h]

structure Stock (N c : ℕ) (k : ℝ) (A D : Finset ℕ) : Prop where
  products : ∀ a ∈ A, 2 ≤ a ∧ 2*a < N ∧ ¬a.Prime
  primes : D ⊆ original N
  compare : A.card ≤ D.card
  large : k*N ≤ A.card*L N^2
  left : flat (bound N) (err N c) A
  right : flat (bound N) (err N c) D

theorem base {N c : ℕ} {k : ℝ} {A D : Finset ℕ}
    (h : Stock N c k A D) :
    ∃ v : ℝ, v ∈ Set.Icc (0:ℝ) 1 ∧
      close (bound N) (2*err N c) A D (fun _ => 1) (fun _ => v) := by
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
  have hlow : ‖(v:ℂ) * (test χ D - if χ = 1 then (D.card:ℂ) else 0)‖ ≤ err N c := by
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

theorem build (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℝ), 1 ≤ k → ∀ (A D : Finset ℕ), Stock N c k A D →
      ((representations N).card:ℝ) ≤ err N (c+10) →
      ∃ U V, Shape N U V ∧ Tests ((c+11:ℕ):ℝ) N U V ∧ k*scale N ≤ 1024*U.card := by
  filter_upwards [many,levels,TwistStock.estimates c,power 2 1024] with N hP ht he hq₀
  intro k hk A D h hr
  obtain ⟨P,hP,hps⟩ := hP
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅⟩ := ht
  obtain ⟨hl,hn,hll,hbig,hma,her,herr,he₁,he₂⟩ := he
  have hpos : 0 < L N := by linarith
  have hroot : 0 ≤ root N := Real.sqrt_nonneg _
  have hE : 0 ≤ err N c := by unfold err; positivity
  have hcard : 2048*(4:ℝ)^t ≤ P.card := by linarith
  have hp : 0 < P.card := by
    exact_mod_cast (show (0:ℝ) < P.card from lt_of_lt_of_le (by positivity) hcard)
  have hsmall : err N c ≤ (A.card:ℝ)/L N^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L N^2)
    linarith only [he₁,h.large,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N) hk]
  let u := fun n => boost t (avg N P n)
  have hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1 := fun n => (bounds _ (TwistStats.avg_bounds _ _ n)).1
  have hlow : root N ≤ EdgeLevel.limit N := le_mul_of_one_le_right hroot
    (Real.one_le_exp (by positivity))
  have hsub : (32*L N)^2 ≤ bound N := le_min hbig ((by linarith only [hq₀] : (32*L N)^2 ≤ root N).trans hlow)
  have hy := lower hcard h₂ hsub hP h.left hsmall
  have hm : k*scale N ≤ 512*mass A u :=
    (TwistStock.min_mass hpos (zero_le_one.trans hk) h.large h₁).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))
  obtain ⟨v,hv,hb⟩ := base h
  have hb' : close (root N * (32*L N)^(2^t:ℕ)) (2*err N c) A D (fun _ => 1) (fun _ => v) :=
    fun q _ χ hq => hb q χ (hq.trans (le_min h₄ (EdgeLevel.contains (by linarith) (by nlinarith) h₃ hll)))
  have hx (p : ℕ) (h : p ∈ P) : 1 ≤ p ∧ N.Coprime p ∧ (p:ℝ) ≤ 32*L N :=
    ⟨(hP p h).1.pos,(hP p h).2.1,(hP p h).2.2.2⟩
  have hf := transfer hp (by linarith : 1 ≤ 32*L N) hx t (by positivity) hb'
  simp only [mul_one] at hf
  have hg : close (Real.sqrt N) (err N (c+10)) A D u (fun n => u n*v) := by
    intro q _ χ hq
    exact (hf q χ hq).trans (by linarith only [her,mul_le_mul_of_nonneg_right h₅ hE])
  have hsafe (a : ℕ) (ha : a ∈ A) (h₀ : u a ≠ 0) : RoundRepair.safe N a := by
    obtain ⟨hm₁,hm₂,hm₃⟩ := h.products a ha
    have hd : 32*L N < ((N-a:ℕ):ℝ) := by
      have hh : 2*(a:ℝ) < N := by exact_mod_cast hm₂
      rw [Nat.cast_sub (by omega : a ≤ N)]
      nlinarith
    exact ⟨hm₁,hm₂,hm₃,TwistStats.avg_safe hP (by omega) hd t h₀⟩
  have hv' (n : ℕ) : u n*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu n).1 hv.1,(mul_le_of_le_one_right (hu n).1 hv.2).trans (hu n).2⟩
  have ha : A ⊆ range N := fun a ha => mem_range.mpr (by have := (h.products a ha).2.1; omega)
  have hil := le_mul_of_one_le_left (by unfold scale; positivity : 0 ≤ scale N) hk
  have hge : 6*err N (c+10) ≤ mass A u := by linarith only [hm,he₂,hil]
  obtain ⟨U,V,hs,hy',hh⟩ := realize hn (by exact (show 2 ≤ L N by linarith))
    ha h.primes hu hv' hsafe hma hr hge hg
  refine ⟨U,V,hs,?_,by linarith only [hm,hy']⟩
  intro q _ χ hq
  rw [tolerance,Real.rpow_natCast]
  exact (hh q χ hq).trans herr

open PrimeTest PrimePair PrimeLayer

def Control (N d : ℕ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → 32*x ≤ N →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ bound N → χ ≠ 1 →
      ‖test χ (block x)‖ ≤ Real.sqrt x * L N^d

theorem enough (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, Control N d → ∃ D ⊆ original N,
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
  refine ⟨block x,?_,?_,?_⟩
  · intro p hp
    obtain ⟨_,hu,hp'⟩ := (PrimeTest.mem hx).mp hp
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp'.one_lt,by exact_mod_cast hu.trans_lt hh⟩,hp'⟩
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

theorem uniform {N d : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y)
    (he : 4096*x*y = N) (hl : 128 ≤ L N) (hb : y ≤ root N * L N)
    (hc : Control N d) :
    flat (bound N) (err N (2*d+4)) (products x y) := by
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have h₁ : 32*x ≤ N := by nlinarith
  have h₂ : 32*y ≤ N := by nlinarith
  have hL : 1 ≤ L N := by linarith
  intro q _ χ hq
  rw [factor hx hy hs,size hx hy hs,Nat.cast_mul]
  unfold err
  split
  next ht =>
    subst χ
    let ψ := (1 : DirichletCharacter ℂ q)
    let a := ((block x).card:ℂ)
    let b := ((block y).card:ℂ)
    have htx : ‖test ψ (block x)‖ ≤ 32*x := by
      refine (norm_sum_le _ _).trans ?_
      have hv := sum_le_sum (s:=block x) (fun (p : ℕ) _ => ψ.norm_le_one (p : ZMod q))
      simpa using hv.trans (by simpa using short hx : (∑ _p ∈ block x, (1:ℝ)) ≤ 32*x)
    have hty : ‖b‖ ≤ 32*y := by unfold b; rw [Complex.norm_natCast]; exact short hy
    have hA := mul_le_mul htx (main_term (hq.trans (min_le_left _ _)) hy) (norm_nonneg _) (by positivity)
    have hB := mul_le_mul (main_term (hq.trans (min_le_left _ _)) hx) hty (norm_nonneg _) (by positivity)
    change ‖test ψ (block x)*test ψ (block y) - a*b‖ ≤ _
    rw [show test ψ (block x)*test ψ (block y) - a*b =
      test ψ (block x)*(test ψ (block y)-b) + (test ψ (block x)-a)*b by ring]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans hA)
      ((norm_mul_le _ _).trans hB)).trans ?_)
    have hp : 128*L N^2 ≤ L N^(2*d+4) :=
      (show 128*L N^2 ≤ L N^3 by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (L N))]).trans
        (pow_le_pow_right₀ hL (by omega))
    linarith only [mul_le_mul_of_nonneg_left hp hr,mul_le_mul_of_nonneg_right hb (show 0 ≤ L N by linarith),
      mul_le_mul_of_nonneg_right (show x ≤ y by linarith) (show 0 ≤ L N by linarith)]
  next ht =>
    rw [sub_zero]
    refine (norm_mul_le _ _).trans ((mul_le_mul (hc x hx h₁ q χ hq ht)
      (hc y hy h₂ q χ hq ht) (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_mul_mul_comm,← Real.sqrt_mul (by linarith),← pow_add,← two_mul]
    exact mul_le_mul (Real.sqrt_le_sqrt (by nlinarith : x*y ≤ N))
      (pow_le_pow_right₀ hL (by omega)) (by positivity) hr

theorem layer {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, regular N A ∧
      (∀ n ∈ A, a*root N < n.minFac ∧ (n.minFac:ℝ) < r*root N) ∧
      ((N:ℝ) ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(N:ℝ) ∧
      (Control N d → flat (bound N) (err N (2*d+4)) A) := by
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
  refine ⟨A,fun n hn => (h₁ n hn).1,?_,?_,?_,uniform hx.1 hy.1 hxy hN hl hu⟩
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

theorem join {Q B C : ℝ} {S T : Finset ℕ} (hd : Disjoint S T)
    (hs : flat Q B S) (ht : flat Q C T) :
    flat Q (B+C) (S ∪ T) := by
  intro q _ χ hq
  have h₁ := hs q χ hq
  have h₂ := ht q χ hq
  unfold test at *
  rw [sum_union hd,card_union_of_disjoint hd,Nat.cast_add]
  have h₀ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_comm] at h₀
  split <;> rename_i h <;> simpa [h] using h₀

theorem layers (d j : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, regular N A ∧
      (∀ n ∈ A, (n.minFac:ℝ) < r*root N) ∧
      ((j:ℝ)*N ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(j:ℝ)*N ∧
      (Control N d → flat (bound N) (j*err N (2*d+4)) A) := by
  induction j generalizing r with
  | zero =>
    filter_upwards with N
    refine ⟨∅,by simp [regular],by simp,by simp,by simp,?_⟩
    intro _ q _ χ _
    simp [test]
  | succ j ih =>
    obtain ⟨a,ha,h⟩ := layer hr d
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
    · intro n hn
      exact (mem_union.mp hn).elim (ht n) (hs n)
    · intro n hn
      rcases mem_union.mp hn with h|h
      · rcases hbound with hb|hb
        · exact (h₅ n h).trans_le hb
        · have hpos : (0:ℝ) < N := by
            have hh := (ht n h).2.1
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
      exact join hd (h₈ h) (h₄ h)

theorem supply (d : ℕ) (k : ℝ) :
    ∀ᶠ N : ℕ in atTop, Control N d →
      ∃ A D, Stock N (2*d+5) k A D := by
  obtain ⟨j,hj⟩ := exists_nat_gt (64*k)
  filter_upwards [layers d j (by norm_num : (0:ℝ)<1),enough d,
    grow.eventually (eventually_ge_atTop (128*(j:ℝ)+1))] with N h hp hl
  intro hc
  obtain ⟨A,ha,_,hlow,hup,hf⟩ := h
  obtain ⟨D,hd,hy,hD⟩ := hp hc
  have hx : 0 < L N := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨A,D,ha,hd,?_,?_,?_,hD⟩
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

theorem test_or_swap (d : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ err N (2*d+15) →
      ¬ Control N d ∨ ∃ D A, Shape N D A ∧ Tests ((2*d+16:ℕ):ℝ) N D A ∧
        B*scale N < D.card := by
  let k := 1024*|B|+1
  have hk : 1 ≤ k := by unfold k; linarith [abs_nonneg B]
  filter_upwards [supply d k,build (2*d+5),grow.eventually (eventually_gt_atTop 0),
    grow₂.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with N h hb hl he hn
  intro hr
  by_cases hc : Control N d
  · obtain ⟨A,D,hs⟩ := h hc
    obtain ⟨U,V,hu,hv,hw⟩ := hb k hk A D hs hr
    refine Or.inr ⟨U,V,hu,hv,?_⟩
    have hpos : 0 < scale N := by
      change 0 < (N:ℝ)*ell N^2/L N^3
      positivity
    unfold k at hw
    linarith only [hw,hpos,mul_le_mul_of_nonneg_right (le_abs_self B) hpos.le]
  exact Or.inl hc

end
end NarrowTest
