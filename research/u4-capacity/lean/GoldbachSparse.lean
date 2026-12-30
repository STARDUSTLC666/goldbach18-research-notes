import GoldbachDual

/-!
# Equivalent formulation by a finite search with integer scores at each target

SparseExact.certified is a pointwise bound given a certificate.
SparseExact.exact_sparse leaves the asymptotic existence question open.
-/

/-!
# Deterministic approximation of a probability vector by a fixed number of choices
-/
namespace SparseSample
open Finset Real
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def mean (w v : ι → ℝ) := ∑ j, w j * v j
def distribution (w : ι → ℝ) := (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1
def center (w v : ι → ℝ) (j : ι) := (v j - mean w v)/2
def counts (u : ι → ℕ) (j : ι) : ℝ := u j

theorem mean_le {w : ι → ℝ} (hw : distribution w) {v : ι → ℝ} (hv : ∀ j, |v j| ≤ 1) :
    |mean w v| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (g:=w) ?_).trans_eq hw.2)
  intro j _
  rw [abs_mul,abs_of_nonneg (hw.1 j)]
  exact mul_le_of_le_one_right (hw.1 j) (hv j)

theorem step {w : ι → ℝ} (hw : distribution w) {v : ι → ℝ} (hv : ∀ j, |v j| ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ j, w j * exp (t * center w v j)) ≤ exp (t^2) := by
  have hc : ∑ j, w j * center w v j = 0 := by
    simp only [center,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,hw.2]
    unfold mean
    ring
  have h (j : ι) : exp (t * center w v j) ≤ (1+t^2) + t*center w v j := by
    have hb : |center w v j| ≤ 1 := by
      rw [center,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_sub (v j) (mean w v),mean_le hw hv,hv j]
    have hx : |t * center w v j| ≤ t := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right ht.1 hb
    have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans ht.2))).2
    have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hs
    linarith
  refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hw.1 j))).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hw.2]
  have hh : ∑ j, w j * (t * center w v j) = 0 := by
    simp_rw [mul_left_comm (w _) t,← mul_sum,hc,mul_zero]
  rw [hh,add_zero,one_mul,one_mul,add_comm]
  exact add_one_le_exp _

theorem choose {w : ι → ℝ} (hw : distribution w) (I : Finset (ι → ℝ))
    (hi : ∀ v ∈ I, ∀ j, |v j| ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (b : (ι → ℝ) → ℝ) :
    ∃ j, (∑ v ∈ I, exp (b v + t * center w v j)) ≤ (∑ v ∈ I, exp (b v))*exp (t^2) := by
  let f (j : ι) := ∑ v ∈ I, exp (b v + t * center w v j)
  let B := (∑ v ∈ I, exp (b v))*exp (t^2)
  have h : ∑ j, w j*f j ≤ B := by
    simp only [f,B,exp_add,mul_sum]
    rw [sum_comm,sum_mul]
    refine sum_le_sum fun v hv => ?_
    simp_rw [mul_left_comm (w _) (exp _),← mul_sum]
    exact mul_le_mul_of_nonneg_left (step hw (hi v hv) ht) (exp_pos _).le
  by_contra! he
  obtain ⟨i,hi'⟩ : ∃ i, 0 < w i := by
    by_contra! hh
    have h' := sum_nonpos (s:=univ) (f:=w) fun j _ => hh j
    linarith [hw.2]
  have hu : ∑ j, w j * B < ∑ j, w j*f j :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (he j).le (hw.1 j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (he i) hi'⟩
  rw [← sum_mul,hw.2,one_mul] at hu
  exact hu.not_ge h

theorem iterate {w : ι → ℝ} (hw : distribution w) (I : Finset (ι → ℝ))
    (hi : ∀ v ∈ I, ∀ j, |v j| ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (m : ℕ) :
    ∃ u : ι → ℕ, ∑ j, u j = m ∧
      (∑ v ∈ I, exp (t * mean (counts u) (center w v))) ≤ (I.card:ℝ)*exp (m*t^2) := by
  induction m with
  | zero =>
    exact ⟨fun _ => 0,by simp,by simp [mean,counts]⟩
  | succ m ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨i,hi'⟩ := choose hw I hi ht (fun v => t * mean (counts u) (center w v))
    let U := fun j => u j + if i = j then 1 else 0
    have hv (x : ι → ℝ) : mean (counts U) x = mean (counts u) x + x i := by
      simp [mean,counts,U,ite_mul,add_mul,sum_add_distrib]
    refine ⟨U,by simp [U,sum_add_distrib,hu],?_⟩
    simp only [hv,mul_add]
    refine hi'.trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le

end
end SparseSample

/-!
# Uniform control of finitely many bounded expectations
-/
namespace SparseApprox
open Finset Real SparseSample
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def radius (m N : ℕ) := 6 * Real.sqrt m * Real.log N

theorem sample {N m : ℕ} (hm : 1 ≤ m) (hl : 2 ≤ Real.log N)
    {w : ι → ℝ} (hw : distribution w) (I : Finset (ι → ℝ))
    (hi : ∀ v ∈ I, ∀ j, |v j| ≤ 1) (hc : I.card ≤ N) :
    ∃ u : ι → ℕ, (∑ j, u j) = m ∧
      ∀ v ∈ I, mean (counts u) v ≤ m * mean w v + radius m N := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hN : 0 < (N:ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (Nat.cast_nonneg _),Real.log_zero] at hl
    norm_num at hl
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans_le hm')
  let t := (Real.sqrt m)⁻¹
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold t; positivity,inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hm')⟩
  obtain ⟨u,hu,h⟩ := SparseSample.iterate hw I hi ht m
  have he : (m:ℝ)*t^2 = 1 := by
    rw [show t = (Real.sqrt m)⁻¹ by rfl,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_inv_cancel₀ (by linarith)
  have hc' : (I.card:ℝ) ≤ Real.exp (Real.log N) := by
    rw [Real.exp_log hN]
    exact_mod_cast hc
  have hu' : ∑ j, counts u j = (m:ℝ) := by unfold counts; exact_mod_cast hu
  refine ⟨u,hu,fun v hv => ?_⟩
  have hh := (single_le_sum (fun i _ => (exp_pos _).le) hv).trans h
  rw [he] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hc' (exp_pos _).le)
  rw [← exp_add,Real.exp_le_exp] at hh'
  unfold t at hh'
  rw [inv_mul_le_iff₀ hp] at hh'
  have hv' : mean (counts u) (center w v) =
      (mean (counts u) v - m*mean w v)/2 := by
    unfold mean center
    simp only [← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,hu']
    rfl
  rw [hv'] at hh'
  unfold radius
  linarith only [hh',mul_le_mul_of_nonneg_left hl hp.le,hp]

theorem from_certificate {N : ℕ} (hn : 4 ≤ N) {F : ι → ℕ → ℝ} {T : ι → ℝ}
    (h : GlobalCertificate.witness N F T) :
    ∃ w : ι → ℝ, distribution w ∧ ∀ S, GlobalPairs.admissible N S →
      mean w T + ∑ n ∈ S, mean w (fun j => -F j n) ≤ 0 := by
  obtain ⟨w,hp,⟨i,hi⟩,hh⟩ := h
  have ht : 0 < ∑ j, w j := lt_of_lt_of_le hi (single_le_sum (fun j _ => hp j) (mem_univ _))
  refine ⟨fun j => w j/(∑ j, w j),⟨fun j => div_nonneg (hp j) ht.le,?_⟩,?_⟩
  · rw [← sum_div,div_self ht.ne']
  intro S hs
  have h' := (add_le_add_right (GlobalPairs.le_peak hn hs (GlobalCertificate.combined w F))
    (∑ j, w j * T j)).trans hh
  simp only [mean,div_mul_eq_mul_div,← sum_div,mul_neg,sum_neg_distrib]
  simpa only [GlobalCertificate.combined,sum_neg_distrib,add_div,neg_div] using
    div_nonpos_of_nonpos_of_nonneg h' ht.le

end
end SparseApprox

/-!
# Sparsifying the whole dual inequality at once
-/
namespace SparseScore
open Finset Real SparseSample SparseApprox GlobalPairs GlobalCertificate
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

theorem card_le {N : ℕ} {S : Finset ℕ} (hs : admissible N S) : (S.card:ℝ) ≤ N := by
  have hh := card_le_card hs.1
  rw [Nat.card_Ioo] at hh
  exact Nat.cast_le.mpr (by omega)

theorem compare {N m : ℕ} (hn : 4 ≤ N) (hm : 1 ≤ m) (hl : 2 ≤ Real.log N)
    {F : ι → ℕ → ℝ} {T : ι → ℝ} (h : witness N F T)
    (hf : ∀ j n, |F j n| ≤ 1) (ht : ∀ j, |T j| ≤ N) :
    ∃ u : ι → ℕ, (∑ j, u j) = m ∧ mean (counts u) T + peak N (combined (counts u) F) ≤
      2*N*radius m N := by
  obtain ⟨w,hw,hw'⟩ := from_certificate hn h
  let col := fun n : ℕ => fun j => -F j n
  let v := fun j => T j / N
  let I := insert v ((Ioo 1 N).image col)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hi (f : ι → ℝ) (hh : f ∈ I) (j : ι) : |f j| ≤ 1 := by
    rcases mem_insert.mp hh with rfl|hg
    · rw [show v j = T j/N by rfl,abs_div,abs_of_pos hN,div_le_iff₀ hN,one_mul]
      exact ht j
    obtain ⟨n,_,rfl⟩ := mem_image.mp hg
    rw [show col n j = - F j n by rfl,abs_neg]
    exact hf _ _
  have hc : I.card ≤ N := by
    refine (card_insert_le _ _).trans ?_
    have he : ((Ioo 1 N).image col).card ≤ (Ioo 1 N).card := card_image_le
    rw [Nat.card_Ioo] at he
    omega
  obtain ⟨u,hu,hh⟩ := sample hm hl hw I hi hc
  have h₁ : mean (counts u) T ≤ m*mean w T + N*radius m N := by
    have hx (a : ι → ℝ) : mean a v = mean a T / N := by
      simp only [mean,v,← mul_div_assoc,← sum_div]
    have he := hh v (mem_insert_self _ _)
    rw [hx,hx,← mul_div_assoc,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hN] at he
    linarith only [he]
  obtain ⟨S,hs,he⟩ := maximum hn (combined (counts u) F)
  have h₂ : (∑ n ∈ S, combined (counts u) F n) ≤
      m * (∑ n ∈ S, mean w (col n)) + N*radius m N := by
    have hh' (n : ℕ) (hg : n ∈ S) :
        combined (counts u) F n ≤ m * mean w (col n) + radius m N := by
      have hx : mean (counts u) (col n) = combined (counts u) F n := by
        simp only [mean,col,combined,mul_neg,sum_neg_distrib]
      rw [← hx]
      exact hh _ (mem_insert_of_mem (mem_image_of_mem _ (hs.1 hg)))
    have h' := sum_le_sum hh'
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h'
    have hr : 0 ≤ radius m N := by unfold radius; positivity
    exact h'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (card_le hs) hr))
  refine ⟨u,hu,?_⟩
  rw [← he]
  unfold col at h₂
  linarith only [h₁,h₂,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) m) (hw' S hs)]

theorem reduce {N m : ℕ} (hn : 4 ≤ N) (hm : 1 ≤ m) (hl : 2 ≤ Real.log N)
    {F : ι → ℕ → ℝ} {T V : ι → ℝ} {E : ℝ} (h : witness N F T)
    (hf : ∀ j n, |F j n| ≤ 1) (ht : ∀ j, |T j| ≤ N)
    (hv : ∀ j, V j + E ≤ T j) (he : 2*N*radius m N + 4*m ≤ m*E) :
    ∃ u : ι → ℕ, (∑ j, u j) = m ∧ mean (counts u) V + peak N (combined (counts u) F) ≤
      -(4*(m:ℝ)) := by
  obtain ⟨u,hu,h'⟩ := compare hn hm hl h hf ht
  have hu' : ∑ j, counts u j = (m:ℝ) := by unfold counts; exact_mod_cast hu
  have hv' : mean (counts u) V + m*E ≤ mean (counts u) T := by
    rw [← hu',sum_mul,mean,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hv j) (Nat.cast_nonneg _)
  exact ⟨u,hu,by linarith only [h',hv',he]⟩

end
end SparseScore

/-!
# Integer tables for a finite check with one-sided rounding
-/
namespace SparseGrid
open Finset Real SparseSample SparseScore GlobalPairs GlobalCertificate
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

structure Table (ι : Type) where
  rhs : ι → ℤ
  row : ι → ℕ → ℤ

def upper (N : ℕ) (x : ℝ) (a : ℤ) : Prop :=
  (N:ℝ)*x ≤ a ∧ (a:ℝ) ≤ N*x + 2

def fits (N : ℕ) (F : ι → ℕ → ℝ) (T : ι → ℝ) (g : Table ι) : Prop :=
  (∀ j, upper N (T j) (g.rhs j)) ∧ (∀ j n, n ∈ Ioo 1 N → upper N (-F j n) (g.row j n))

omit [Fintype ι] in
theorem exists_table (N : ℕ) (F : ι → ℕ → ℝ) (T : ι → ℝ) :
    ∃ g, fits N F T g := by
  have h (x : ℝ) : upper N x ⌈N*x⌉ :=
    ⟨Int.le_ceil _,by linarith only [Int.ceil_lt_add_one (N*x)]⟩
  exact ⟨⟨fun j => ⌈N*T j⌉,fun j n => ⌈N*(-F j n)⌉⟩,fun j => h _,fun j n _ => h _⟩

def dot (u : ι → ℕ) (r : ι → ℤ) : ℤ := ∑ j, (u j:ℤ)*r j
def line (u : ι → ℕ) (g : Table ι) (n : ℕ) : ℤ := dot u (fun j => g.row j n)

def score (N : ℕ) (g : Table ι) (u : ι → ℕ) : ℤ :=
  dot u g.rhs + ∑ i ∈ slots N, max 0
    (max (if 1 < i then line u g i else 0) (line u g (N-i)))

theorem score_eq (N : ℕ) (g : Table ι) (u : ι → ℕ) :
    (score N g u:ℝ) = (dot u g.rhs:ℝ) + peak N (fun n => line u g n) := by
  simp [score,peak,low,high,apply_ite ((↑) : ℤ → ℝ)]

theorem dot_bounds {N m : ℕ} {x : ι → ℝ} {r : ι → ℤ} {u : ι → ℕ}
    (hu : ∑ j, u j = m) (h : ∀ j, upper N (x j) (r j)) :
    N*mean (counts u) x ≤ (dot u r:ℝ) ∧
    (dot u r:ℝ) ≤ N*mean (counts u) x + 2*m := by
  have hm : ∑ j, counts u j = (m:ℝ) := by unfold counts; exact_mod_cast hu
  unfold dot mean
  push_cast
  rw [← hm,mul_sum,mul_sum,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h j).1 (Nat.cast_nonneg _)
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm (N:ℝ),mul_comm (2:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (h j).2 (Nat.cast_nonneg _)

theorem bounds {N m : ℕ} (hn : 4 ≤ N) {u : ι → ℕ} (hu : ∑ j, u j = m)
    {F : ι → ℕ → ℝ} {T : ι → ℝ} {g : Table ι} (hg : fits N F T g) :
    N*(mean (counts u) T + peak N (combined (counts u) F)) ≤ (score N g u:ℝ) ∧
    (score N g u:ℝ) ≤ N*(mean (counts u) T + peak N (combined (counts u) F)) + 4*N*m := by
  let v := combined (counts u) F
  let z (n : ℕ) : ℝ := line u g n
  have ht := dot_bounds hu hg.1
  have hb (n : ℕ) (hn' : n ∈ Ioo 1 N) :
      N*v n ≤ z n ∧ z n ≤ N*v n + 2*m := by
    have hh := dot_bounds hu (x:=fun j => -F j n) (r:=fun j => g.row j n) (fun j => hg.2 j n hn')
    simpa only [v,z,line,mean,mul_neg,sum_neg_distrib,combined] using hh
  rw [score_eq]
  constructor
  · obtain ⟨S,hs,he⟩ := maximum hn v
    have hh := sum_le_sum (fun n h => (hb n (hs.1 h)).1) (s:=S)
    rw [← mul_sum,he] at hh
    rw [mul_add]
    exact add_le_add ht.1 (hh.trans (le_peak hn hs z))
  obtain ⟨S,hs,he⟩ := maximum hn z
  have hh := sum_le_sum (fun n h => (hb n (hs.1 h)).2) (s:=S)
  rw [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  have hx := mul_le_mul_of_nonneg_left (le_peak hn hs v) (Nat.cast_nonneg (α:=ℝ) N)
  have hy := mul_le_mul_of_nonneg_right (SparseScore.card_le hs) (Nat.cast_nonneg (α:=ℝ) m)
  have hu' := mul_le_mul_of_nonneg_right (show 1 ≤ (N:ℝ) by exact_mod_cast (by omega : 1 ≤ N))
    (Nat.cast_nonneg (α:=ℝ) m)
  change (dot u g.rhs:ℝ) + peak N z ≤ (N:ℝ)*(mean (counts u) T + peak N v) + _
  linarith only [hh,hx,hy,hu',ht.2]

end
end SparseGrid

/-!
# Absorbing the sampling costs even with any fixed power of log saved
-/
namespace SparseLength
open Filter Real TwistLevels SparseApprox SemiprimeReduction PairedAsymptotic
open scoped Classical
noncomputable section

def budget (N k : ℕ) : ℕ := ⌈(N:ℝ) / (L N ^ k)^2⌉₊

theorem cost {N k : ℕ} (d : ℕ) (hn : 4 ≤ N) (hl : 64 ≤ L N) :
    1 ≤ budget N k ∧ 2*N*radius (budget N k) N + 4*(budget N k:ℝ) ≤
      (budget N k:ℝ)*err N (d+k+10) := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN : 0 < (N:ℝ) := by linarith
  have hL : 1 ≤ L N := by linarith
  have hp : 0 < L N := by linarith
  let m := budget N k
  have hm : (0:ℝ) < m := lt_of_lt_of_le
    (show (0:ℝ) < N / (L N^k)^2 by positivity) (Nat.le_ceil _)
  have hh : (N:ℝ) ≤ m * (L N^k)^2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hs : root N ≤ Real.sqrt m * L N^k := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hm.le]
    exact ⟨by positivity,hh⟩
  have hr : 1 ≤ root N := Real.one_le_sqrt.mpr hn'
  have hh' : (N:ℝ) * Real.sqrt m ≤ m * root N * L N^k := by
    have hx := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ root N * Real.sqrt m by exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h₁ : (root N)^2 = (N:ℝ) := Real.sq_sqrt hN.le
    have h₂ := Real.sq_sqrt hm.le
    linarith only [hx,congrArg (fun r : ℝ => r * Real.sqrt m) h₁,
      congrArg (fun r : ℝ => r * root N * L N^k) h₂]
  have hh'' : 16*(L N^k * L N) ≤ L N^(d+k+10) := by
    have hpow : 16 ≤ L N^(d+9) :=
      (show 16 ≤ L N by linarith).trans (le_self_pow₀ hL (by omega))
    rw [show d+k+10=(d+9)+(k+1) by omega,pow_add,pow_succ]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have h₃ := one_le_mul_of_one_le_of_one_le hr (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n:=k) hL) hL)
  have hr' : 0 ≤ root N := by linarith
  refine ⟨by exact_mod_cast (show 0 < m by exact_mod_cast hm),?_⟩
  change 2*(N:ℝ)*(6*Real.sqrt m*L N) + 4*m ≤ m*(root N*L N^(d+k+10))
  linarith only [mul_le_mul_of_nonneg_right hh' hp.le,mul_le_mul_of_nonneg_left hh''
    (show 0 ≤ (m:ℝ)*root N by positivity),mul_le_mul_of_nonneg_left h₃ hm.le]

theorem scale_le (M : ℝ) : ∀ᶠ N : ℕ in atTop, M * scale N ≤ N := by
  filter_upwards [logpower 2 M,grow.eventually (eventually_ge_atTop 1)] with N he hl
  change M*((N:ℝ)*ell N^2/L N^3) ≤ N
  have hp : 0 < L N := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh := he.trans (le_self_pow₀ hl (by decide : (3:ℕ) ≠ 0))
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)]

theorem adjust {N k d : ℕ} {C : ℝ} (hc : C ≤ d) (hl : 64 ≤ L N) :
    2*tolerance C N ≤ err N (d+k+10) := by
  have hL : 1 ≤ L N := by linarith
  have he : tolerance C N ≤ root N * L N^d := by
    unfold tolerance root L
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hc) (Real.sqrt_nonneg _)
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hx : 2 ≤ L N^(k+10) := (show 2 ≤ L N by linarith).trans (le_self_pow₀ hL (by omega))
  rw [err,show d+k+10=d+(k+10) by omega,pow_add]
  linarith only [he,mul_le_mul_of_nonneg_left hx
    (mul_nonneg hr (pow_nonneg (zero_le_one.trans hL) d))]

end
end SparseLength

/-!
# U4 is equivalent to finding short integer certificates
-/
namespace SparseExact
open Filter Finset Real GlobalPairs GlobalRows GlobalCertificate GlobalRepair
  SparseLength SparseSample SparseGrid TwistLevels TwistStock
  SemiprimeReduction PairedAsymptotic SwapAveraging
open scoped Classical
noncomputable section

def passes (N k : ℕ) (g : Table (Index N)) : Prop :=
  ∃ u : Index N → ℕ, (∑ j, u j) = budget N k ∧ score N g u ≤ 0

def Claim (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ g, fits N (feature N) (target N (2*tolerance C N) (M*scale N)) g → passes N k g

theorem bounded {N : ℕ} (hp : 2*(original N).card + 3 < N)
    {M E : ℝ} (hm : 0 < M) (he : 0 ≤ E) (he' : 4*E ≤ scale N)
    (hf : scale N ≤ N) (ht : M * scale N ≤ N) :
    ∀ j, |target N (2*E) (M*scale N) j| ≤ N := by
  have hs : 0 ≤ scale N := by linarith only [he,he']
  have hp' : 2*((original N).card:ℝ) ≤ N := by
    exact_mod_cast (by omega : 2*(original N).card ≤ N)
  intro j
  cases j with
  | none =>
    simp only [target,abs_neg,abs_of_nonneg (mul_nonneg hm.le hs)]
    exact ht
  | some i =>
    rw [target]
    refine (abs_add_le _ _).trans ?_
    have h : |∑ n ∈ original N, i.val n| ≤ (original N).card := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using sum_le_sum (s:=original N)
        (fun n _ => RoundTests.rows_bounded _ _ i.property n)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*E)]
    linarith only [he',hf,hp',h]

theorem required (k : ℕ) (h : Published) : Claim k := by
  intro C _
  obtain ⟨d,hd⟩ := exists_nat_gt C
  obtain ⟨M,hm,hw⟩ := GlobalExact.required h ((d+k+10:ℕ):ℝ) (by positivity)
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [hw,estimates (d+k),enough,scale_le 1,scale_le M] with N hv ht hp hf hM
  intro hev
  have hn : 4 ≤ N := by omega
  have hl := ht.1
  have hl' : 2 ≤ Real.log N := (show (2:ℝ) ≤ 64 by norm_num).trans hl
  have he : 0 ≤ err N (d+k+10) := by
    have hL : 0 < L N := by linarith
    unfold err root
    positivity
  have hs : 3072*err N (d+k+10) ≤ scale N := ht.2.2.2.2.2.2.2.2
  have hw' : witness N (feature N) (target N (2*err N (d+k+10)) (M*scale N)) := by
    have hw'' := hv hev
    unfold tolerance at hw''
    rw [Real.rpow_natCast] at hw''
    exact hw''
  have hx (j : Index N) (n : ℕ) : |feature N j n| ≤ 1 := by
    cases j with
    | none => exact GlobalChanges.bad_le _
    | some i => exact RoundTests.rows_bounded _ _ i.property _
  have hv' (j : Index N) :
      target N (2*tolerance C N) ((M+1)*scale N) j + err N (d+k+10) ≤
        target N (2*err N (d+k+10)) (M*scale N) j := by
    cases j with
    | none =>
      simp only [target]
      linarith only [hs,he]
    | some i =>
      simp only [target]
      linarith only [adjust (k:=k) hd.le hl]
  obtain ⟨h₁,h₂⟩ := cost (k:=k) d hn hl
  rw [one_mul] at hf
  obtain ⟨u,hu,hu'⟩ := SparseScore.reduce hn h₁ hl' hw' hx
    (bounded hp hm he (by linarith only [hs,he]) hf hM) hv' h₂
  intro g hg
  refine ⟨u,hu,?_⟩
  have hh := (SparseGrid.bounds hn hu hg).2
  have hu'' : (score N g u:ℝ) ≤ 0 := by
    linarith only [hh,mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) N)]
  exact_mod_cast hu''

theorem accept {N k : ℕ} (hn : 4 ≤ N)
    {F : Index N → ℕ → ℝ} {T : Index N → ℝ} {g : Table (Index N)}
    (hg : fits N F T g) (h : passes N k g) :
    witness N F T := by
  obtain ⟨u,hu,hv⟩ := h
  have hh := (SparseGrid.bounds hn hu hg).1.trans (show (score N g u:ℝ) ≤ 0 by exact_mod_cast hv)
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨counts u,fun j => Nat.cast_nonneg _,?_,le_of_mul_le_mul_left (by rw [mul_zero]; exact hh) hp⟩
  by_contra! he
  have hz : ∑ j, counts u j ≤ 0 := sum_nonpos (fun j _ => he j)
  unfold counts at hz
  have hz' : ∑ j, u j ≤ 0 := by exact_mod_cast hz
  have hl : 0 < L N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : (0:ℝ) < budget N k := lt_of_lt_of_le
    (show (0:ℝ) < N / (L N^k)^2 by positivity) (Nat.le_ceil _)
  have h2 : 0 < budget N k := by exact_mod_cast h1
  omega

theorem certified {N k : ℕ} (hn : 4 ≤ N) {C H : ℝ} {g : Table (Index N)}
    (hg : fits N (feature N) (target N (2*tolerance C N) H) g) (h : passes N k g)
    {D A : Finset ℕ} (hs : Shape N D A) (ht : CharacterTransfer.Tests C N D A) :
    (D.card:ℝ) ≤ H := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hn' : 0 < N := by omega
  have hp : 0 < tolerance C N := by unfold tolerance; positivity
  exact GlobalBridge.bound_swap hn hp.le (lt_two_mul_self hp) (accept hn hg h) hs ht

theorem finite_test {N k : ℕ} (g : Table (Index N)) :
    passes N k g ↔ ∃ u : Index N → Fin (budget N k + 1),
      (∑ j, (u j).val) = budget N k ∧ score N g (fun j => (u j).val) ≤ 0 := by
  constructor
  · rintro ⟨u,hu,hv⟩
    have h (j : Index N) : u j < budget N k + 1 := by
      have hh := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    exact ⟨fun j => ⟨u j,h j⟩,hu,hv⟩
  rintro ⟨u,hu,hv⟩
  exact ⟨fun j => (u j).val,hu,hv⟩

theorem sufficient {k : ℕ} (h : Claim k) : Published := by
  apply GlobalExact.sufficient
  intro C hc
  obtain ⟨M,hm,hw⟩ := h C hc
  refine ⟨M,hm,?_⟩
  filter_upwards [hw,eventually_ge_atTop 4] with N hv hn
  intro he
  obtain ⟨g,hg⟩ := exists_table N (feature N) (target N (2*tolerance C N) (M*scale N))
  exact accept hn hg (hv he g hg)

theorem exact_sparse (k : ℕ) : SemiprimeReduction.Published ↔ Claim k :=
  ⟨required k,sufficient⟩

end
end SparseExact
