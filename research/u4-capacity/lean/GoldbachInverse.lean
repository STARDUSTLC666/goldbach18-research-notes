import GoldbachCertificates

/-!
# U4 forces large character sums at targets with few representations

PrimeInverse.test_or_swap is unconditional.
PrimeInverse.abundance assumes both U4 and the stated prime sum estimate.
This file proves neither of those two assumptions.
-/

/-!
# Rounding real weights for an entire finite family by exponential potentials
-/
namespace RoundWeights
open Finset Real
open scoped Classical
noncomputable section

theorem one_step {w v t : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : |v| ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-w)*exp (t*(-w)*v) + w*exp (t*(1-w)*v) ≤ exp (t^2) := by
  have h (a : ℝ) (ha : |a| ≤ 1) :
      exp (t*a*v) ≤ 1+t*a*v+t^2 := by
    have hx : |t*a*v| ≤ t := by
      rw [abs_mul,abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (mul_nonneg ht.1 (abs_nonneg _)) hv).trans
        (mul_le_of_le_one_right ht.1 ha)
    have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans ht.2))).2
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh'
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (h (-w) (by rw [abs_neg,abs_of_nonneg hw.1]; exact hw.2))
    (sub_nonneg.mpr hw.2)
  have h₂ := mul_le_mul_of_nonneg_left (h (1-w) (by
    rw [abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact sub_le_self _ hw.1)) hw.1
  linarith only [h₁,h₂,add_one_le_exp (t^2)]

def pot (I : Finset (ℕ → ℝ)) (b : (ℕ → ℝ) → ℝ) := ∑ v ∈ I, exp (b v)

theorem choose (I : Finset (ℕ → ℝ)) (hi : ∀ v ∈ I, ∀ x, |v x| ≤ 1)
    {w t : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (b : (ℕ → ℝ) → ℝ) (x : ℕ) :
    pot I (fun v => b v + t*(-w)*v x) ≤ pot I b * exp (t^2) ∨
    pot I (fun v => b v + t*(1-w)*v x) ≤ pot I b * exp (t^2) := by
  have h : (1-w)*pot I (fun v => b v + t*(-w)*v x) +
      w*pot I (fun v => b v + t*(1-w)*v x) ≤ pot I b * exp (t^2) := by
    unfold pot
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_mul]
    refine sum_le_sum fun v hv => ?_
    rw [exp_add,exp_add]
    linarith only [mul_le_mul_of_nonneg_left (one_step hw (hi v hv x) ht) (exp_pos (b v)).le]
  by_contra! hn
  rcases eq_or_lt_of_le hw.2 with he|hl
  · subst w
    exact (not_le.mpr hn.2) (by simpa using h)
  · linarith only [h,mul_lt_mul_of_pos_left hn.1 (sub_pos.mpr hl),
      mul_le_mul_of_nonneg_left hn.2.le hw.1]

theorem select (I : Finset (ℕ → ℝ)) (hi : ∀ v ∈ I, ∀ x, |v x| ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (S : Finset ℕ) :
    ∃ V ⊆ S, pot I (fun v => t*((∑ x ∈ V, v x) - ∑ x ∈ S, w x*v x)) ≤
      (I.card:ℝ)*exp (S.card*t^2) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [pot]⟩
  | @insert x S hx ih =>
    obtain ⟨V,hV,h⟩ := ih
    let b := fun v : ℕ → ℝ => t*((∑ i ∈ V, v i) - ∑ i ∈ S, w i*v i)
    have hb : pot I b * exp (t^2) ≤ (I.card:ℝ)*exp ((insert x S).card*t^2) := by
      rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le
    rcases choose I hi (hw x) ht b x with h₁|h₂
    · refine ⟨V,hV.trans (subset_insert _ _),le_trans (le_of_eq ?_) (h₁.trans hb)⟩
      apply congrArg (pot I)
      funext v
      rw [sum_insert hx]
      unfold b
      ring
    · refine ⟨insert x V,insert_subset_insert x hV,le_trans (le_of_eq ?_) (h₂.trans hb)⟩
      apply congrArg (pot I)
      funext v
      rw [sum_insert (fun hh => hx (hV hh)),sum_insert hx]
      unfold b
      ring

theorem rounding {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ Real.log N)
    (I : Finset (ℕ → ℝ)) (hi : ∀ v ∈ I, ∀ x, |v x| ≤ 1)
    (hc : (I.card:ℝ) ≤ 8 * (N:ℝ)^2)
    (w : ℕ → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (S : Finset ℕ) (hs : S.card ≤ N) :
    ∃ V ⊆ S, ∀ v ∈ I, (∑ x ∈ V, v x) - ∑ x ∈ S, w x*v x ≤
      6 * Real.sqrt N * Real.log N := by
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans_le hN)
  have hr : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN
  let t := (Real.sqrt N)⁻¹
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold t; positivity,inv_le_one_of_one_le₀ hr⟩
  obtain ⟨V,hv,h⟩ := select I hi w hw ht S
  refine ⟨V,hv,fun v hm => ?_⟩
  have he : S.card*t^2 ≤ (1:ℝ) := by
    unfold t
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg N),← div_eq_mul_inv,div_le_iff₀ (by linarith)]
    simpa using (Nat.cast_le.mpr hs : (S.card:ℝ) ≤ N)
  have h8 : (8:ℝ) ≤ exp 3 := by
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have he' := pow_le_pow_left₀ (by norm_num) h₂ 3
    rw [show (3:ℝ) = 1+1+1 by norm_num, exp_add,exp_add]
    linarith only [he']
  have hx : (I.card:ℝ) * exp (S.card*t^2) ≤ exp (6 * Real.log N) := by
    refine (mul_le_mul (hc.trans (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)))
      (Real.exp_le_exp.mpr he) (exp_pos _).le (by positivity)).trans ?_
    have hn : (N:ℝ)^2 = exp (Real.log N + Real.log N) := by
      rw [exp_add,exp_log (by linarith : (0:ℝ) < N),sq]
    rw [hn,← exp_add,← exp_add,Real.exp_le_exp]
    linarith
  have hh := Real.exp_le_exp.mp ((single_le_sum (fun u _ => (exp_pos _).le) hm).trans (h.trans hx))
  unfold t at hh
  rw [inv_mul_le_iff₀ hp] at hh
  linarith only [hh]

end
end RoundWeights

/-!
# Simultaneous approximation of all character sums, including the mass
-/
namespace RoundTests
open Finset Real RoundWeights ResidueSwap
open scoped Classical
noncomputable section

def testsAt (q : ℕ) : Finset (ℕ → ℂ) :=
  if _ : NeZero q then
    univ.image fun χ : DirichletCharacter ℂ q => fun n : ℕ => χ (n : ZMod q)
  else ∅

def family (N : ℕ) := insert (fun _ => (1:ℂ)) ((Icc 1 N).biUnion testsAt)

theorem contains {N q : ℕ} [NeZero q] (hq : q ≤ N) (χ : DirichletCharacter ℂ q) :
    (fun n : ℕ => χ (n : ZMod q)) ∈ family N := by
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  refine ⟨q,mem_Icc.mpr ⟨NeZero.pos q,hq⟩,?_⟩
  rw [testsAt,dite_eq_left (inferInstance : NeZero q)]
  exact mem_image_of_mem _ (mem_univ χ)

theorem bounded {N : ℕ} {f : ℕ → ℂ} (hf : f ∈ family N) (x : ℕ) : ‖f x‖ ≤ 1 := by
  rcases mem_insert.mp hf with rfl|h
  · simp
  obtain ⟨q,hq,hf⟩ := mem_biUnion.mp h
  have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
  rw [testsAt,dite_eq_left (inferInstance : NeZero q)] at hf
  obtain ⟨χ,_,rfl⟩ := mem_image.mp hf
  exact χ.norm_le_one _

theorem count (N : ℕ) : (family N).card ≤ N*N+1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine card_biUnion_le.trans ?_
  have h (q : ℕ) (hq : q ∈ Icc 1 N) : (testsAt q).card ≤ N := by
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    rw [testsAt,dite_eq_left (inferInstance : NeZero q)]
    refine card_image_le.trans ?_
    rw [card_univ,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact (Nat.totient_le _).trans (mem_Icc.mp hq).2
  simpa [Nat.card_Icc] using sum_le_sum h

def signs (f : ℕ → ℂ) : Finset (ℕ → ℝ) :=
  {fun n => (f n).re,fun n => -(f n).re,fun n => (f n).im,fun n => -(f n).im}

def rows (N : ℕ) := (family N).biUnion signs

theorem size {N : ℕ} (hn : 1 ≤ (N:ℝ)) : ((rows N).card:ℝ) ≤ 8 * (N:ℝ)^2 := by
  have h (f : ℕ → ℂ) (_ : f ∈ family N) : (signs f).card ≤ 4 := by
    unfold signs
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_insert_le _ _).trans (by simp)
  have h₁ : (rows N).card ≤ (N*N+1)*4 := by
    refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
    simpa using Nat.mul_le_mul_right 4 (count N)
  have h₂ : ((rows N).card:ℝ) ≤ ((N:ℝ)*N+1)*4 := by exact_mod_cast h₁
  nlinarith

theorem rows_bounded (N : ℕ) (v : ℕ → ℝ) (hv : v ∈ rows N) (x : ℕ) : |v x| ≤ 1 := by
  obtain ⟨f,hf,h⟩ := mem_biUnion.mp hv
  have hr := (Complex.abs_re_le_norm _).trans (bounded hf x)
  have hi := (Complex.abs_im_le_norm _).trans (bounded hf x)
  simp only [signs,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [hr,hi]

def mass (S : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ S, w x
def weighted {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ x ∈ S, (w x:ℂ) * χ (x : ZMod q)
def margin (N : ℕ) := 12 * Real.sqrt N * Real.log N

theorem pick {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ Real.log N)
    (S : Finset ℕ) (hs : S.card ≤ N) (w : ℕ → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) :
    ∃ V ⊆ S, |(V.card:ℝ) - mass S w| ≤ margin N ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ N →
        ‖test χ V - weighted χ S w‖ ≤ margin N := by
  obtain ⟨V,hV,h⟩ := rounding hN hl (rows N) (rows_bounded _) (size hN) w hw S hs
  have key (f : ℕ → ℂ) (hf : f ∈ family N) :
      ‖(∑ x ∈ V, f x) - ∑ x ∈ S, (w x:ℂ)*f x‖ ≤ margin N := by
    have hh (v : ℕ → ℝ) (hv : v ∈ signs f) := h v (mem_biUnion.mpr ⟨f,hf,hv⟩)
    have h₁ := hh (fun x => (f x).re) (by simp [signs])
    have h₂ := hh (fun x => -(f x).re) (by simp [signs])
    have h₃ := hh (fun x => (f x).im) (by simp [signs])
    have h₄ := hh (fun x => -(f x).im) (by simp [signs])
    simp only [mul_neg,sum_neg_distrib] at h₂ h₄
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_sum,Complex.im_sum,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    unfold margin
    refine (add_le_add (abs_le.mpr ⟨?_,h₁⟩) (abs_le.mpr ⟨?_,h₃⟩)).trans (by linarith)
    · linarith only [h₂]
    · linarith only [h₄]
  refine ⟨V,hV,?_,fun q _ χ hq => key _ (contains hq χ)⟩
  have hv := key (fun _ => 1) (mem_insert_self _ _)
  simp only [sum_const,nsmul_eq_mul,mul_one,← Complex.ofReal_sum] at hv
  rw [← Real.norm_eq_abs,← Complex.norm_real, Complex.ofReal_sub,Complex.ofReal_natCast]
  exact hv

end
end RoundTests

/-!
# Repairing the cardinality and covering every genuine pair
-/
namespace RoundRepair
open Finset Real RoundTests ResidueSwap SwapAveraging PairedBound CharacterTransfer
open scoped Classical
noncomputable section

def safe (N a : ℕ) := 2 ≤ a ∧ 2*a < N ∧ ¬ a.Prime ∧ ¬ (N-a).Prime

theorem shape {N : ℕ} {D A : Finset ℕ} (hd : D ⊆ original N)
    (ha : ∀ a ∈ A, safe N a) (he : D.card = A.card) (hr : representations N ⊆ D) :
    Shape N D A := by
  refine ⟨fun p h => ⟨(mem_filter.mp (hd h)).2,(mem_Ioo.mp (mem_filter.mp (hd h)).1).2⟩,?_,he,?_⟩
  · intro a h
    obtain ⟨h₁,h₂,h₃,_⟩ := ha a h
    exact ⟨h₁,by omega,h₃⟩
  intro _ x hx y hy hxy
  rcases mem_union.mp hx with hp|hp <;> rcases mem_union.mp hy with hq|hq
  · obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    have h := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact hn (hr (mem_filter.mpr ⟨hm,by rwa [show N-x=y by omega]⟩))
  · have h := (ha y hq).2.2.2
    rw [show N-y=x by omega] at h
    exact h (mem_filter.mp (mem_sdiff.mp hp).1).2
  · have h := (ha x hp).2.2.2
    rw [show N-x=y by omega] at h
    exact h (mem_filter.mp (mem_sdiff.mp hq).1).2
  · have := (ha x hp).2.1
    have := (ha y hq).2.1
    omega

theorem trim {R S : Finset ℕ} (hr : R ⊆ S) {k : ℕ} (hl : R.card ≤ k) (hu : k ≤ S.card) :
    ∃ U ⊆ S, R ⊆ U ∧ U.card = k := by
  obtain ⟨V,hv,he⟩ := exists_subset_card_eq
    (show k-R.card ≤ (S \ R).card by rw [card_sdiff_of_subset hr]; omega)
  have hh : Disjoint V R := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hv h)).2
  exact ⟨V ∪ R,union_subset (hv.trans sdiff_subset) hr,subset_union_right,
    by rw [card_union_of_disjoint hh,he]; omega⟩

theorem diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X Y : Finset ℕ} (h : X ⊆ Y) :
    ‖test χ Y - test χ X‖ ≤ (Y.card:ℝ) - X.card := by
  unfold test
  rw [← sum_sdiff_eq_sub h]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun (x : ℕ) _ => χ.norm_le_one (x : ZMod q))).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

theorem repair {N : ℕ} {U V : Finset ℕ} {M E : ℝ} (hu : U ⊆ original N)
    (hv : ∀ a ∈ V, safe N a) (hr : ((representations N).card:ℝ) ≤ E)
    (hm : 2*E ≤ M) (h₁ : |(U.card:ℝ)-M| ≤ E) (h₂ : |(V.card:ℝ)-M| ≤ E)
    (ht : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
      ‖test χ V - test χ U‖ ≤ E) :
    ∃ D A, Shape N D A ∧ M-E ≤ (D.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A - test χ D‖ ≤ 7*E := by
  let R := representations N
  let S := U ∪ R
  have hs : R ⊆ S := subset_union_right
  have hsub : U ⊆ S := subset_union_left
  have h₃ : (U.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hsub)
  have h₄ : (S.card:ℝ) ≤ (U.card:ℝ) + R.card := by exact_mod_cast card_union_le U R
  have hr' : (R.card:ℝ) ≤ E := hr
  obtain ⟨hl,hb⟩ := abs_le.mp h₁
  obtain ⟨hh,ha⟩ := abs_le.mp h₂
  let k := min S.card V.card
  have hlk : M-E ≤ (k:ℝ) := by
    unfold k
    rw [Nat.cast_min]
    exact le_min (by linarith) (by linarith)
  have hrk : R.card ≤ k := by exact_mod_cast (show (R.card:ℝ) ≤ k by linarith)
  obtain ⟨D,hD,hrD,heD⟩ := trim hs hrk (min_le_left _ _)
  obtain ⟨A,hA,heA⟩ := exists_subset_card_eq (show k ≤ V.card from min_le_right _ _)
  have hS : S ⊆ original N := union_subset hu (filter_subset _ _)
  refine ⟨D,A,shape (hD.trans hS) (fun a h => hv a (hA h)) (heD.trans heA.symm) hrD,
    by rwa [heD],?_⟩
  intro q _ χ hq
  have hV := diff χ hA
  have hU := diff χ hsub
  have hD' := diff χ hD
  rw [heA] at hV
  rw [heD] at hD'
  have h₀ := norm_sub_le_norm_sub_add_norm_sub (test χ A) (test χ V) (test χ D)
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (test χ V) (test χ U) (test χ D)
  have h₆ := norm_sub_le_norm_sub_add_norm_sub (test χ U) (test χ S) (test χ D)
  rw [norm_sub_rev (test χ A) (test χ V)] at h₀
  rw [norm_sub_rev (test χ U) (test χ S)] at h₆
  linarith only [hV,hU,hD',h₀,h₅,h₆,ht q χ hq,h₄,hr',ha,hb,hlk]

end
end RoundRepair

/-!
# From a pair of fractional distributions to a genuine admissible swap
-/
namespace RoundApply
open Finset Real RoundTests RoundRepair PairedBound SwapAveraging ResidueSwap
open scoped Classical
noncomputable section

def close (Q E : ℝ) (A D : Finset ℕ) (w v : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Q →
    ‖weighted χ A w - weighted χ D v‖ ≤ E

theorem plain (S : Finset ℕ) (w : ℕ → ℝ) :
    weighted (1 : DirichletCharacter ℂ 1) S w = (mass S w:ℂ) := by
  unfold weighted mass
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime x 1).mpr (Nat.coprime_one_right x)),mul_one]

theorem totals {A D : Finset ℕ} {w v : ℕ → ℝ} {Q E : ℝ}
    (hQ : 1 ≤ Q) (ht : close Q E A D w v) :
    |mass A w - mass D v| ≤ E := by
  have hh := ht 1 1 (by simpa using hQ)
  rw [plain,plain,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

theorem realize {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ Real.log N)
    {A D : Finset ℕ} (ha : A ⊆ range N) (hd : D ⊆ original N)
    {w v : ℕ → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hv : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a ∈ A, w a ≠ 0 → safe N a)
    {E : ℝ} (he : margin N ≤ E) (hr : ((representations N).card:ℝ) ≤ E)
    (hm : 6*E ≤ mass A w) (ht : close (Real.sqrt N) E A D w v) :
    ∃ D' A', Shape N D' A' ∧ mass A w / 2 ≤ (D'.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A' - test χ D'‖ ≤ 21*E := by
  have hsq := Real.one_le_sqrt.mpr hN
  have hd' : D ⊆ range N :=
    fun _ h => mem_range.mpr (mem_Ioo.mp (mem_filter.mp (hd h)).1).2
  let B := A.filter fun a => w a ≠ 0
  have hb : B ⊆ range N := (filter_subset _ _).trans ha
  have hvw (f : ℕ → ℂ) : (∑ a ∈ B, (w a:ℂ)*f a) = ∑ a ∈ A, (w a:ℂ)*f a := by
    refine sum_subset (filter_subset _ _) ?_
    intro a h hh
    have hz : w a = 0 := by_contra (fun hn => hh (mem_filter.mpr ⟨h,hn⟩))
    simp [hz]
  have hmass : mass B w = mass A w := by
    refine sum_subset (filter_subset _ _) ?_
    intro a h hh
    exact by_contra (fun hn => hh (mem_filter.mpr ⟨h,hn⟩))
  obtain ⟨U,hu,h₁,h₂⟩ := pick hN hl D (by simpa using card_le_card hd') v hv
  obtain ⟨V,hV,h₃,h₄⟩ := pick hN hl B (by simpa using card_le_card hb) w hw
  rw [hmass] at h₃
  have hx := totals hsq ht
  have hp : 0 ≤ E := (Nat.cast_nonneg _).trans hr
  have hU : |(U.card:ℝ) - mass A w| ≤ 3*E := by
    rw [abs_le] at h₁ hx ⊢
    constructor <;> linarith
  have hsafe (a : ℕ) (h : a ∈ V) : safe N a :=
    hs a (mem_filter.mp (hV h)).1 (mem_filter.mp (hV h)).2
  have htest (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ Real.sqrt N) :
      ‖test χ V - test χ U‖ ≤ 3*E := by
    have huq : q ≤ N := by
      exact Nat.cast_le (α:=ℝ) |>.mp (hq.trans (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩))
    have h₅ := h₄ q χ huq
    have heq : weighted χ B w = weighted χ A w := hvw (fun a => χ (a : ZMod q))
    rw [heq] at h₅
    have h₆ := h₂ q χ huq
    rw [norm_sub_rev] at h₆
    refine (norm_sub_le_norm_sub_add_norm_sub _ (weighted χ A w) _).trans ?_
    refine (add_le_add h₅ ((norm_sub_le_norm_sub_add_norm_sub _ (weighted χ D v) _).trans
      (add_le_add (ht q χ hq) h₆))).trans ?_
    linarith
  obtain ⟨D',A',hg,hh,hk⟩ := repair (hu.trans hd) hsafe (show ((representations N).card:ℝ) ≤ 3*E
    by linarith) (by linarith : 2*(3*E) ≤ mass A w) hU (h₃.trans (by linarith)) htest
  refine ⟨D',A',hg,by linarith,fun q _ χ hq => ?_⟩
  linarith only [hk q χ hq]

end
end RoundApply

/-!
# Testing divisibility of the complement using the full character family
-/
namespace TwistMask
open Finset Real RoundApply RoundTests ResidueSwap
open scoped Classical
noncomputable section

def hit (N m n : ℕ) : ℝ := if (N : ZMod m) = (n : ZMod m) then 1 else 0

def twist {m q : ℕ} (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (m*q) :=
  DirichletCharacter.changeLevel (dvd_mul_right m q) ψ *
  DirichletCharacter.changeLevel (dvd_mul_left q m) χ

theorem lift {m d n : ℕ} (h : m ∣ d) (hn : n.Coprime d) (ψ : DirichletCharacter ℂ m) :
    DirichletCharacter.changeLevel h ψ (n : ZMod d) = ψ (n : ZMod m) := by
  rw [← ZMod.coe_unitOfCoprime n hn,DirichletCharacter.changeLevel_eq_cast_of_dvd,
    ZMod.coe_unitOfCoprime,ZMod.cast_natCast h]

theorem eval {m q : ℕ} (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twist ψ χ (n : ZMod (m*q)) = ψ (n : ZMod m) * χ (n : ZMod q) := by
  by_cases h : n.Coprime (m*q)
  · rw [twist,MulChar.mul_apply,lift _ h,lift _ h]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n (m*q)).mp h)]
  rw [Nat.coprime_mul_iff_right,not_and_or] at h
  rcases h with h|h
  · rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime n m).mp h),zero_mul]
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp h),mul_zero]

theorem restrict {N m q : ℕ} [NeZero m] (hc : N.Coprime m)
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ ψ : DirichletCharacter ℂ m, ψ (N : ZMod m)⁻¹ * weighted (twist ψ χ) S w =
      (m.totient:ℂ)*weighted χ S (fun n => hit N m n * w n) := by
  unfold weighted
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have he := DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    ((ZMod.isUnit_iff_coprime N m).mpr hc) (n : ZMod m)
  simp_rw [eval,show ∀ a b : ℂ, a * ((w n:ℂ) * (b * χ (n : ZMod q))) =
    (a*b)*((w n:ℂ) * χ (n : ZMod q)) from fun a b => by ring]
  rw [← sum_mul,he,hit]
  split <;> simp

theorem compare {m : ℕ} [NeZero m] {N : ℕ} (x : DirichletCharacter ℂ m → ℂ)
    {E : ℝ} (h : ∀ ψ, ‖x ψ‖ ≤ E) :
    ‖∑ ψ : DirichletCharacter ℂ m, ψ (N : ZMod m)⁻¹ * x ψ‖ ≤ (m.totient:ℝ)*E := by
  have he : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => E) (fun ψ _ => ?_)).trans ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (h ψ))
  · rw [sum_const,card_univ,he,nsmul_eq_mul]

theorem single {N m : ℕ} [NeZero m] (hc : N.Coprime m)
    {Q E : ℝ} {A D : Finset ℕ} {w v : ℕ → ℝ}
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hle : ((m*q:ℕ):ℝ) ≤ Q)
    (ht : close Q E A D w v) :
    ‖weighted χ A (fun n => hit N m n * w n) -
      weighted χ D (fun n => hit N m n * v n)‖ ≤ E := by
  have hh := compare (N:=N) (fun ψ : DirichletCharacter ℂ m =>
    weighted (twist ψ χ) A w - weighted (twist ψ χ) D v) (fun ψ => ht _ (twist ψ χ) hle)
  simp_rw [mul_sub] at hh
  rw [sum_sub_distrib,restrict hc,restrict hc,← mul_sub,norm_mul,Complex.norm_natCast] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m))

def flat (Q E : ℝ) (A : Finset ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), (m:ℝ) ≤ Q →
    ‖test χ A - (if χ = 1 then (A.card:ℂ) else 0)‖ ≤ E

theorem count {N m : ℕ} [NeZero m] (hc : N.Coprime m) {Q E : ℝ} {A : Finset ℕ}
    (h : flat Q E A) (hle : (m:ℝ) ≤ Q) :
    |mass A (hit N m) - (A.card:ℝ) / m.totient| ≤ E := by
  have hh := compare (N:=N) (fun ψ : DirichletCharacter ℂ m =>
    test ψ A - (if ψ = 1 then (A.card:ℂ) else 0)) (fun ψ => h m ψ hle)
  simp_rw [mul_sub] at hh
  have h₁ : (∑ ψ : DirichletCharacter ℂ m, ψ (N : ZMod m)⁻¹ * test ψ A) =
      (m.totient:ℂ)*(mass A (hit N m):ℂ) := by
    unfold test mass
    simp_rw [mul_sum]
    rw [sum_comm,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime N m).mpr hc),hit]
    split <;> simp
  rw [sum_sub_distrib,h₁] at hh
  have hi : IsUnit (N : ZMod m)⁻¹ := by
    have hh : IsUnit (((N:ℤ) : ZMod m)) := by simpa using ((ZMod.isUnit_iff_coprime N m).mpr hc)
    simpa using ZMod.isUnit_inv hh
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,MulChar.one_apply hi,one_mul] at hh
  have he : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hv : (m.totient:ℂ)*(mass A (hit N m):ℂ) - A.card =
      (((m.totient:ℝ) * (mass A (hit N m) - (A.card:ℝ)/m.totient):ℝ):ℂ) := by
    rw [mul_sub,mul_div_cancel₀ _ he.ne']
    push_cast
    rfl
  rw [hv,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos he] at hh
  exact le_of_mul_le_mul_left hh he

end
end TwistMask

/-!
# A bounded polynomial in the fraction of divisibility tests passed
-/
namespace TwistBoost
open Finset Real RoundApply RoundTests TwistMask
open scoped Classical
noncomputable section

def avg (N : ℕ) (P : Finset ℕ) (n : ℕ) := (∑ p ∈ P, hit N p n) / P.card

def cost (t : ℕ) : ℝ := (8:ℝ)^(2^t:ℕ) / 8

def boost : ℕ → ℝ → ℝ
  | 0, x => x
  | t+1, x => 4 * boost t x * (1 - boost t x)

theorem zero (t : ℕ) : boost t 0 = 0 := by induction t <;> simp_all [boost]

theorem bounds (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    boost t x ∈ Set.Icc (0:ℝ) 1 ∧ boost t x ≤ 4^t*x ∧
    4^t*x - (4^t)^2*x^2 ≤ boost t x := by
  induction t with
  | zero => simpa [boost,hx] using (sq_nonneg x)
  | succ t ih =>
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := ih
    rw [boost,pow_succ]
    refine ⟨⟨mul_nonneg (by positivity) (sub_nonneg.mpr h₂),?_⟩,?_,?_⟩
    · nlinarith [sq_nonneg (2*boost t x - 1)]
    · nlinarith only [h₃,sq_nonneg (boost t x)]
    · have hh := pow_le_pow_left₀ h₁ h₃ 2
      linarith only [h₄,hh,sq_nonneg (4^t*x)]

theorem formula {q : ℕ} (χ : DirichletCharacter ℂ q) (S P : Finset ℕ) (w : ℕ → ℝ) (N : ℕ) :
    weighted χ S (fun n => avg N P n * w n) =
      (∑ p ∈ P, weighted χ S (fun n => hit N p n * w n)) / P.card := by
  unfold weighted avg
  rw [sum_comm (s:=P),Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
  rw [← sum_mul,← sum_mul]
  ring

theorem average {N : ℕ} {P : Finset ℕ} (hp : 0 < P.card)
    {B Q E : ℝ} (hP : ∀ p ∈ P, 1 ≤ p ∧ N.Coprime p ∧ (p:ℝ) ≤ B)
    {A D : Finset ℕ} {w v : ℕ → ℝ} (h : close (Q*B) E A D w v) :
    close Q E A D (fun n => avg N P n * w n) (fun n => avg N P n * v n) := by
  intro q _ χ hq
  have hi (p : ℕ) (hh : p ∈ P) :
      ‖weighted χ A (fun n => hit N p n * w n) -
       weighted χ D (fun n => hit N p n * v n)‖ ≤ E := by
    obtain ⟨h₁,h₂,h₃⟩ := hP p hh
    have : NeZero p := ⟨Nat.ne_of_gt h₁⟩
    exact single h₂ χ (by rw [Nat.cast_mul,mul_comm]
                          exact mul_le_mul hq h₃ (by positivity) ((Nat.cast_nonneg _).trans hq)) h
  rw [formula,formula,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast hp : (0:ℝ)<P.card)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hi).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem cost_succ (t : ℕ) : cost (t+1) = 8 * (cost t)^2 := by
  unfold cost
  rw [pow_succ 2 t,pow_mul]
  ring

theorem one_le (t : ℕ) : 1 ≤ cost t := by
  induction t with
  | zero => norm_num [cost]
  | succ t ih => rw [cost_succ]; nlinarith

theorem step {Q E H : ℝ} (he : 0 ≤ E) (hh : 1 ≤ H) {A D : Finset ℕ}
    {u w v : ℕ → ℝ}
    (h₁ : close Q (H*E) A D (fun n => u n*w n) (fun n => u n*v n))
    (h₂ : close Q (H*(H*E)) A D (fun n => u n*(u n*w n)) (fun n => u n*(u n*v n))) :
    close Q (8*H^2*E) A D (fun n => 4*u n*(1-u n)*w n) (fun n => 4*u n*(1-u n)*v n) := by
  intro q _ χ hq
  have h₃ (S : Finset ℕ) (f : ℕ → ℝ) :
      weighted χ S (fun n => 4*u n*(1-u n)*f n) =
        4*(weighted χ S (fun n => u n*f n) - weighted χ S (fun n => u n*(u n*f n))) := by
    unfold weighted
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [h₃,h₃,← mul_sub,sub_sub_sub_comm,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h₁ q χ hq) (h₂ q χ hq))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg (zero_le_one.trans hh) he)]

theorem transfer {N : ℕ} {P : Finset ℕ} (hp : 0 < P.card)
    {B : ℝ} (hb : 1 ≤ B) (hP : ∀ p ∈ P, 1 ≤ p ∧ N.Coprime p ∧ (p:ℝ) ≤ B)
    {A D : Finset ℕ} (t : ℕ) {Q E : ℝ} (he : 0 ≤ E)
    {w v : ℕ → ℝ} (h : close (Q*B^(2^t:ℕ)) E A D w v) :
    close Q (cost t * E) A D
      (fun n => boost t (avg N P n)*w n) (fun n => boost t (avg N P n)*v n) := by
  induction t generalizing Q E w v with
  | zero =>
    simp only [pow_zero,pow_one] at h
    rw [show cost 0 = 1 by norm_num [cost],one_mul]
    exact average hp hP h
  | succ t ih =>
    rw [pow_succ 2 t,pow_mul,sq,← mul_assoc] at h
    have h₂ := ih he h
    have h₃ := ih (mul_nonneg (zero_le_one.trans (one_le t)) he) h₂
    have h₁ : close Q (cost t*E) A D
        (fun n => boost t (avg N P n)*w n) (fun n => boost t (avg N P n)*v n) := by
      intro q _ χ hq
      exact h₂ q χ (hq.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hq)
        (one_le_pow₀ hb)))
    rw [cost_succ]
    exact step he (one_le t) h₁ h₃

end
end TwistBoost

/-!
# First and second moments of the fraction of hits
-/
namespace TwistStats
open Finset Real RoundTests TwistMask TwistBoost
open scoped Classical
noncomputable section

def band (N : ℕ) (L : ℝ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ N.Coprime p ∧ L < p ∧ (p:ℝ) ≤ 32*L

theorem pair {N a p q : ℕ} (h : p.Coprime q) :
    hit N p a * hit N q a = hit N (p*q) a := by
  simp only [hit,ZMod.natCast_eq_natCast_iff,Nat.modEq_and_modEq_iff_modEq_mul h |>.symm]
  split_ifs <;> simp_all

theorem avg_bounds (N : ℕ) (P : Finset ℕ) (a : ℕ) :
    avg N P a ∈ Set.Icc (0:ℝ) 1 := by
  have h (p : ℕ) : hit N p a ∈ Set.Icc (0:ℝ) 1 := by unfold hit; split <;> simp
  refine ⟨div_nonneg (sum_nonneg (fun i _ => (h i).1)) (by positivity),?_⟩
  have hs : ∑ p ∈ P, hit N p a ≤ (P.card:ℝ) := by
    simpa using sum_le_sum (s:=P) (fun i _ => (h i).2)
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg P.card)).trans (div_self_le_one _)

theorem avg_safe {N a : ℕ} {P : Finset ℕ} {L : ℝ} (hP : band N L P)
    (ha : a < N) (hbig : 32*L < (N-a:ℕ)) (t : ℕ) (h : boost t (avg N P a) ≠ 0) :
    ¬(N-a).Prime := by
  intro hq
  apply h
  have hn (p : ℕ) (hp : p ∈ P) : hit N p a = 0 := by
    unfold hit
    simp only [ZMod.natCast_eq_natCast_iff]
    refine ite_eq_right (fun hd => ?_)
    have hd := (Nat.modEq_iff_dvd' ha.le).mp hd.symm
    have he := (hq.eq_one_or_self_of_dvd p hd).resolve_left (hP p hp).1.ne_one
    exact ((hP p hp).2.2.2.trans_lt hbig).ne (by rw [he])
  rw [avg,sum_eq_zero hn,zero_div,zero]

theorem phi_bounds {p : ℕ} {L : ℝ} (hl : 2 ≤ L) (hp : p.Prime) (h₁ : L < p)
    (h₂ : (p:ℝ) ≤ 32*L) :
    L/2 ≤ (p.totient:ℝ) ∧ (p.totient:ℝ) ≤ 32*L := by
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  constructor <;> linarith

theorem first {N : ℕ} {P A : Finset ℕ} {L E : ℝ}
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ (N:ℝ)) (hP : band N L P)
    (hf : flat N E A) (he : E ≤ (A.card:ℝ)/L^2) (p : ℕ) (hp : p ∈ P) :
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

theorem second {N : ℕ} {P A : Finset ℕ} {L E : ℝ}
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ (N:ℝ)) (hP : band N L P)
    (hf : flat N E A) (he : E ≤ (A.card:ℝ)/L^2)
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
  have hle : ((p*q:ℕ):ℝ) ≤ N := by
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

end
end TwistStats

/-!
# Net mass after amplification, with an explicit overlap allowance
-/
namespace TwistYield
open Finset Real RoundTests TwistMask TwistBoost TwistStats
open scoped Classical
noncomputable section

theorem mean {N : ℕ} {P A : Finset ℕ} {L E : ℝ} (hp : 0 < P.card)
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ (N:ℝ)) (hP : band N L P)
    (hf : flat N E A) (he : E ≤ (A.card:ℝ)/L^2) :
    (A.card:ℝ)/(64*L) ≤ ∑ a ∈ A, avg N P a := by
  have h := sum_le_sum (fun p hp => (first hl hn hP hf he p hp).1)
  unfold avg
  rw [← Finset.sum_div,le_div_iff₀ (by positivity : (0:ℝ) < P.card),sum_comm,mul_comm]
  rwa [sum_const,nsmul_eq_mul] at h

theorem square {N : ℕ} {P A : Finset ℕ} {L E : ℝ} (hp : 0 < P.card)
    (hl : 64 ≤ L) (hn : (32*L)^2 ≤ (N:ℝ)) (hP : band N L P)
    (hf : flat N E A) (he : E ≤ (A.card:ℝ)/L^2) :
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

theorem loss {K L m r : ℝ} (hk : 0 < K) (hr : 0 ≤ r)
    (hm : 2048*K ≤ m) (hl : 2048*K ≤ L) :
    K^2 * (3*r/L/m + 5*r/L^2) ≤ K*r/(128*L) := by
  have hp : 0 < L := by linarith
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 3*r/L by positivity)
    (show (0:ℝ) < 2048*K by positivity) hm
  have h₂ := div_le_div_of_nonneg_left (show 0 ≤ 5*r by positivity)
    (show 0 < L*(2048*K) by positivity) (mul_le_mul_of_nonneg_left hl hp.le)
  rw [← sq] at h₂
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg K)).trans ?_
  field_simp
  nlinarith [mul_nonneg hk.le hr]

theorem lower {N : ℕ} {P A : Finset ℕ} {L E : ℝ} {t : ℕ}
    (hp : 2048*(4:ℝ)^t ≤ P.card) (hl : 2048*(4:ℝ)^t ≤ L)
    (hn : (32*L)^2 ≤ (N:ℝ)) (hP : band N L P)
    (hf : flat N E A) (he : E ≤ (A.card:ℝ)/L^2) :
    (4:ℝ)^t*A.card/(128*L) ≤ mass A (fun n => boost t (avg N P n)) := by
  have hv : 0 < P.card := by exact_mod_cast (show (0:ℝ) < P.card from lt_of_lt_of_le (by positivity) hp)
  have h₀ : 64 ≤ L := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=t)]
  have hh := mul_le_mul_of_nonneg_left (mean hv h₀ hn hP hf he) (show (0:ℝ) ≤ 4^t by positivity)
  have hw := (mul_le_mul_of_nonneg_left (square hv h₀ hn hP hf he) (sq_nonneg ((4:ℝ)^t))).trans
    (loss (by positivity) (Nat.cast_nonneg _) hp hl)
  have h := sum_le_sum (s:=A) (fun a _ => (bounds t (avg_bounds N P a)).2.2)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at h
  unfold mass
  simp only [div_eq_mul_inv,mul_inv] at hh hw ⊢
  linarith only [hh,hw,h]

end
end TwistYield

/-!
# Prime intervals, auxiliary primes, and the number of iterations
-/
namespace TwistLevels
open Filter Topology Finset Real PrimeWindow PrimeBand TruncatedProducts PrimeFamilies TwistBoost
open scoped Classical
noncomputable section

def L (N : ℕ) := Real.log N
def ell (N : ℕ) := Real.log (L N)
def root (N : ℕ) := Real.sqrt N
def err (N c : ℕ) := root N * L N ^ c

theorem grow : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem grow₂ : Tendsto ell atTop atTop := Real.tendsto_log_atTop.comp grow

theorem powers (k : ℕ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ k ≤ Real.sqrt x := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ k / Real.sqrt x) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0,(ht.const_mul C).eventually
    (gt_mem_nhds (by simp : C*(0:ℝ)<1))] with x hx h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact h.le

theorem power (k : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * L N ^ k ≤ root N :=
  (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (powers k C)

theorem logpower (k : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * ell N ^ k ≤ L N := by
  filter_upwards [grow.eventually (powers k C),grow.eventually (eventually_ge_atTop 1)] with N h hl
  exact h.trans (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)

theorem interval : ∀ᶠ x : ℝ in atTop,
    8*x ≤ ∑ p ∈ PrimeBand.band x (32*x), Real.log p := by
  have ht : Tendsto (fun x : ℝ => 32*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [tendsto_nat_floor_atTop.eventually theta_bounds,
    (tendsto_nat_floor_atTop.comp ht).eventually theta_bounds,
    eventually_ge_atTop 1] with x h₁ h₂ hx
  have hm : primes x ⊆ primes (32*x) := nested (Nat.floor_mono (by linarith))
  have he : (∑ p ∈ PrimeBand.band x (32*x), Real.log p) + theta ⌊x⌋₊ =
      theta ⌊32*x⌋₊ := sum_sdiff hm
  have hv : ((⌊32*x⌋₊:ℕ):ℝ)/2 ≤ theta ⌊32*x⌋₊ := h₂.1
  linarith [h₁.2,Nat.floor_le (by linarith : 0 ≤ x),Nat.lt_floor_add_one (32*x)]

theorem outside {L : ℝ} (hl : 32 ≤ L)
    (hi : 8*L ≤ ∑ p ∈ PrimeBand.band L (32*L), Real.log p)
    (S : Finset ℕ) (hs : (∑ p ∈ S, Real.log p) ≤ L) :
    L ≤ ((PrimeBand.band L (32*L) \ S).card:ℝ) * Real.log L := by
  let B := PrimeBand.band L (32*L)
  have he := sum_sdiff (f:=fun p : ℕ => Real.log p) (show B ∩ S ⊆ B from inter_subset_left)
  have hv : B \ (B ∩ S) = B \ S := by ext; simp
  rw [hv] at he
  have hu : (∑ p ∈ B ∩ S, Real.log p) ≤ L :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => Real.log_natCast_nonneg p)).trans hs
  have hw : ∑ p ∈ B \ S, Real.log p ≤ ∑ _p ∈ B \ S, 2*Real.log L := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨ha,hb,_⟩ := (mem_band (y:=L) (z:=32*L) (by linarith) (by linarith)).mp
      (mem_sdiff.mp hp).1
    have hd := Real.log_le_log (by linarith : (0:ℝ)<p) (hb.trans (by nlinarith : 32*L ≤ L^2))
    rw [Real.log_pow] at hd
    norm_num at hd
    exact hd
  rw [sum_const,nsmul_eq_mul] at hw
  change 8*L ≤ ∑ p ∈ B, Real.log p at hi
  change L ≤ ((B \ S).card:ℝ)*Real.log L
  linarith

theorem many : ∀ᶠ N : ℕ in atTop, ∃ P : Finset ℕ, TwistStats.band N (L N) P ∧
    2048*(ell N)^2 ≤ P.card := by
  filter_upwards [grow.eventually interval,grow.eventually (eventually_ge_atTop 32),
    grow₂.eventually (eventually_gt_atTop 0),logpower 3 2048,eventually_ge_atTop 1]
    with N hi hl he hp hn
  have hv := good.factors N
  have hlog : ∑ p ∈ N.primeFactors, Real.log p ≤ L N := by
    rw [← log_value hv]
    exact Real.log_le_log (Nat.cast_pos.mpr hv.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N)))
  refine ⟨PrimeBand.band (L N) (32*L N) \ N.primeFactors,?_,?_⟩
  · intro p h
    obtain ⟨hm,hh⟩ := mem_sdiff.mp h
    obtain ⟨h₁,h₂,h₃⟩ := (mem_band (by linarith) (by linarith)).mp hm
    exact ⟨h₃,(h₃.coprime_iff_not_dvd.mpr
      (fun hd => hh (Nat.mem_primeFactors.mpr ⟨h₃,hd,Nat.ne_of_gt hn⟩))).symm,h₁,h₂⟩
  · apply le_of_mul_le_mul_right _ he
    exact (show 2048*ell N^2*ell N ≤ L N by linarith only [hp]).trans
      (outside hl hi _ hlog)

theorem levels : ∀ᶠ N : ℕ in atTop, ∃ t : ℕ,
    (ell N)^2 ≤ 4*4^t ∧ 2048*(4:ℝ)^t ≤ L N ∧ (4:ℝ)^t ≤ (ell N)^2 ∧
    root N * (32*L N)^(2^t:ℕ) ≤ N ∧ cost t ≤ L N^7 := by
  filter_upwards [grow.eventually (eventually_ge_atTop 32),grow₂.eventually (eventually_ge_atTop 1),
    logpower 2 2048,eventually_ge_atTop 1] with N hl he hh hn
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near he (by norm_num : (1:ℝ)<2)
  have hv : (4:ℝ)^t ≤ (ell N)^2 := by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) ht 2
  have hp : 0 < L N := by linarith
  have hp' : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨t,?_,by linarith only [hv,hh],hv,?_,?_⟩
  · have hd := pow_le_pow_left₀ (by linarith) ht'.le 2
    rw [pow_succ 2 t,mul_pow,← pow_mul,mul_comm t, pow_mul] at hd
    linarith only [hd,show (2:ℝ)^2=4 by norm_num,show ((2:ℝ)^2)^t=4^t by norm_num]
  · have hd : Real.log (32*L N) ≤ 2*ell N := by
      have h := Real.log_le_log (by positivity : 0 < 32*L N) (by nlinarith : 32*L N ≤ L N^2)
      rw [Real.log_pow] at h
      simpa [ell] using h
    unfold root
    rw [← Real.log_le_log_iff (by positivity) hp',Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hp'.le,Real.log_pow]
    have hu := mul_le_mul (show ((2^t:ℕ):ℝ) ≤ ell N by simpa using ht) hd
      (Real.log_nonneg (by linarith)) (by linarith)
    change L N / 2 + _ ≤ L N
    nlinarith only [hu,hh,sq_nonneg (ell N)]
  · unfold cost
    apply le_trans (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8))
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hh' := mul_le_mul (show ((2^t:ℕ):ℝ) ≤ ell N by simpa using ht)
      (show Real.log 8 ≤ 7 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)])
      (Real.log_nonneg (by norm_num)) (by linarith)
    simpa [ell,mul_comm] using hh'

end
end TwistLevels

/-!
# Exact finite hypotheses on the unweighted sets
-/
namespace TwistStock
open Filter Finset Real RoundApply RoundTests TwistMask TwistBoost TwistLevels
  SwapAveraging PairedBound PairedAsymptotic CharacterTransfer ResidueSwap
open scoped Classical
noncomputable section

structure Stock (N c : ℕ) (k : ℝ) (A D : Finset ℕ) : Prop where
  products : ∀ a ∈ A, 2 ≤ a ∧ 2*a < N ∧ ¬a.Prime
  primes : D ⊆ original N
  compare : A.card ≤ D.card
  large : k*N ≤ A.card*L N^2
  left : flat N (err N c) A
  right : flat N (err N c) D

theorem base {N c : ℕ} {k : ℝ} {A D : Finset ℕ}
    (h : Stock N c k A D) :
    ∃ v : ℝ, v ∈ Set.Icc (0:ℝ) 1 ∧
      close N (2*err N c) A D (fun _ => 1) (fun _ => v) := by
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

theorem estimates (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, 64 ≤ L N ∧ 1 ≤ (N:ℝ) ∧ 1 ≤ ell N ∧
      (32*L N)^2 ≤ (N:ℝ) ∧
      margin N ≤ err N (c+10) ∧
      2*L N^7 * err N c ≤ err N (c+10) ∧
      21*err N (c+10) ≤ err N (c+11) ∧
      err N c * (L N)^4 ≤ (N:ℝ) ∧
      3072*err N (c+10) ≤ scale N := by
  filter_upwards [grow.eventually (eventually_ge_atTop 64),
    grow₂.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
    power 1 32,power (c+4) 1,power (c+13) 3072] with N hl he hn hs hu hv
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < L N := by linarith
  have hsq : (root N)^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  rw [pow_one] at hs
  have h₁ : 12 ≤ L N^(c+9) := by
    exact (show 12 ≤ L N by linarith).trans (le_self_pow₀ (by linarith) (by omega))
  have h₂ : 2 ≤ L N^3 := (show 2 ≤ L N by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  refine ⟨hl,hn',he,(pow_le_pow_left₀ (by positivity) hs 2).trans_eq hsq,?_,?_,?_,?_,?_⟩
  · change 12*root N*L N ≤ root N*L N^(c+9+1)
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp.le
  · unfold err
    rw [show c+10=c+7+3 by omega,pow_add,pow_add]
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ root N * L N^c * L N^7 by positivity)]
  · unfold err
    rw [show c+11=c+10+1 by omega,pow_succ _ (c+10)]
    linarith only [mul_le_mul_of_nonneg_left (show 21 ≤ L N by linarith)
      (show 0 ≤ root N * L N^(c+10) by positivity)]
  · unfold err
    rw [one_mul,pow_add] at hu
    linarith only [mul_le_mul_of_nonneg_left hu hr,hsq]
  · change 3072*(root N * L N^(c+10)) ≤ (N:ℝ)*ell N^2/L N^3
    rw [le_div_iff₀ (by positivity)]
    rw [show c+13=c+10+3 by omega,pow_add] at hv
    have hx := mul_le_mul_of_nonneg_left (one_le_pow₀ he (n:=2)) (Nat.cast_nonneg N)
    linarith only [mul_le_mul_of_nonneg_left hv hr,hx,hsq]

theorem min_mass {N t : ℕ} {k a : ℝ} (hl : 0 < L N)
    (hk : 0 ≤ k) (ha : k*N ≤ a*L N^2) (ht : ell N^2 ≤ 4*4^t) :
    k*scale N ≤ 512 * (4^t*a/(128*L N)) := by
  change k*((N:ℝ)*ell N^2/L N^3) ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ k*N by positivity),
    mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 4^t)]

end
end TwistStock

/-!
# Turning the two unweighted sets into a counterexample at any target with few pairs
-/
namespace TwistBuild
open Filter Finset Real RoundApply RoundTests TwistMask TwistBoost TwistLevels TwistStock
  SwapAveraging PairedBound PairedAsymptotic CharacterTransfer SemiprimeReduction
open scoped Classical
noncomputable section

theorem build (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℝ), 1 ≤ k → ∀ (A D : Finset ℕ), Stock N c k A D →
      ((representations N).card:ℝ) ≤ err N (c+10) →
      ∃ U V, Shape N U V ∧ Tests ((c+11:ℕ):ℝ) N U V ∧ k*scale N ≤ 1024*U.card := by
  filter_upwards [many,levels,estimates c] with N hP ht he
  intro k hk A D h hr
  obtain ⟨P,hP,hps⟩ := hP
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅⟩ := ht
  obtain ⟨hl,hn,_,hbig,hma,her,herr,he₁,he₂⟩ := he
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
  have hy := TwistYield.lower hcard h₂ hbig hP h.left hsmall
  have hm : k*scale N ≤ 512*mass A u :=
    (min_mass hpos (zero_le_one.trans hk) h.large h₁).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))
  obtain ⟨v,hv,hb⟩ := base h
  have hb' : close (root N * (32*L N)^(2^t:ℕ)) (2*err N c) A D (fun _ => 1) (fun _ => v) :=
    fun q _ χ hq => hb q χ (hq.trans h₄)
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

theorem obstruction (h : Published) (c : ℕ) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ᶠ N : ℕ in atTop, Even N →
      (∃ A D, Stock N c k A D) → err N (c+10) < ((representations N).card:ℝ) := by
  obtain ⟨C,H,hC,_,hh⟩ := h ((c+11:ℕ):ℝ) (by positivity)
  refine ⟨1024*C+1,by linarith,?_⟩
  filter_upwards [build c,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H),
    grow.eventually (eventually_gt_atTop 0),grow₂.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N hb hn hl he hp
  rintro heven ⟨A,D,hs⟩
  by_contra! hr
  obtain ⟨U,V,hu,hv,hk⟩ := hb _ (by linarith : 1 ≤ 1024*C+1) A D hs hr
  have hu' := hh N U V heven hn hu.1 hu.2.1 hu.2.2.1
    ((PrimitiveTests.shape_pair N U V).mpr hu.2.2.2) hv
  have hh' : (U.card:ℝ) ≤ C * scale N := hu'.trans_eq (by unfold scale; ring)
  have hx : 0 < scale N := by
    change 0 < (N:ℝ)*ell N^2/L N^3
    positivity
  linarith only [hk,hh',hx]

end
end TwistBuild

/-!
# The only analytic condition used in the inverse implication
-/
namespace PrimeTest
open Filter Finset Real PrimeFamilies PrimeBand TruncatedProducts TwistLevels
  ResidueSwap SwapAveraging TwistMask
open scoped Classical
noncomputable section

def block (x : ℝ) := band x (32*x)

def Control (N d : ℕ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → 32*x ≤ N →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ N → χ ≠ 1 →
      ‖test χ (block x)‖ ≤ Real.sqrt x * L N^d

theorem mem {x : ℝ} (hx : 1 ≤ x) {p : ℕ} :
    p ∈ block x ↔ x < p ∧ (p:ℝ) ≤ 32*x ∧ p.Prime :=
  mem_band (by linarith) (by linarith)

theorem lower {N : ℕ} {x : ℝ} (hx : 1 ≤ x) (ht : 32*x ≤ N)
    (h : 8*x ≤ ∑ p ∈ block x, Real.log p) :
    8*x ≤ (block x).card*L N := by
  have hh (p : ℕ) (hp : p ∈ block x) : Real.log p ≤ L N := by
    obtain ⟨h₁,h₂,_⟩ := (mem hx).mp hp
    exact Real.log_le_log (by linarith) (h₂.trans ht)
  simpa using h.trans (sum_le_sum hh)

theorem upper {N : ℕ} {x : ℝ} (hx : 1 ≤ x) (ht : 32*x ≤ N)
    (hs : (N:ℝ) ≤ x^4)
    (h : ((primes (32*x)).card:ℝ) ≤ 2*(32*x)/Real.log (32*x)) :
    (block x).card*L N ≤ 256*x := by
  have hv : ((block x).card:ℝ) ≤ (primes (32*x)).card := by
    exact_mod_cast (card_le_card (show block x ⊆ primes (32*x) from sdiff_subset))
  have hl : L N ≤ 4*Real.log (32*x) := by
    have hh := Real.log_le_log (by linarith : (0:ℝ)<N)
      (hs.trans (pow_le_pow_left₀ (by linarith : 0 ≤ x) (by linarith : x ≤ 32*x) 4))
    rw [Real.log_pow] at hh
    simpa [L] using hh
  have he := (le_div_iff₀ (Real.log_pos (by linarith : 1 < 32*x))).mp (hv.trans h)
  linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (block x).card)]

theorem short {x : ℝ} (hx : 1 ≤ x) : ((block x).card:ℝ) ≤ 32*x := by
  have hh : block x ⊆ Icc 1 ⌊32*x⌋₊ := by
    intro p h
    obtain ⟨_,hp,ha⟩ := (mem hx).mp h
    exact mem_Icc.mpr ⟨ha.pos,Nat.le_floor hp⟩
  have ha : (block x).card ≤ ⌊32*x⌋₊ := by simpa [Nat.card_Icc] using card_le_card hh
  exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (by linarith))

theorem main_term {N q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ N)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖test (1 : DirichletCharacter ℂ q) (block x) - (block x).card‖ ≤ 2*L N := by
  let S := block x
  let F := S.filter (fun p => ¬ p.Coprime q)
  have hu : F ⊆ q.primeFactors := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have hp := ((mem hx).mp hm).2.2
    exact Nat.mem_primeFactors.mpr ⟨hp,of_not_not (mt hp.coprime_iff_not_dvd.mpr hn),NeZero.ne q⟩
  have hc : (F.card:ℝ) ≤ 2*L N := by
    have hv := good.factors q
    have hm : (∑ p ∈ q.primeFactors, Real.log p) ≤ L N := by
      rw [← log_value hv]
      exact Real.log_le_log (Nat.cast_pos.mpr hv.pos)
        ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))).trans hq)
    have he (p : ℕ) (hp : p ∈ F) : (1:ℝ)/2 ≤ Real.log p := by
      have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2)
        (show (2:ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primeFactors (hu hp)).two_le)
      linarith [Real.log_two_gt_d9]
    have hh := (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg hu
      (fun p _ _ => Real.log_natCast_nonneg p)).trans hm)
    rw [sum_const,nsmul_eq_mul] at hh
    linarith
  have hi (p : ℕ) : (1 : DirichletCharacter ℂ q) (p : ZMod q) =
      (1:ℂ) - (if ¬p.Coprime q then 1 else 0) := by
    by_cases h : ¬p.Coprime q
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p q).mp h),ite_eq_left h,sub_self]
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr (not_not.mp h)),
        ite_eq_right h,sub_zero]
  unfold test
  simp only [hi,sum_sub_distrib,Finset.sum_boole,sum_const,nsmul_eq_mul,mul_one,
    sub_right_comm _ _ ((block x).card:ℂ),sub_self,zero_sub,norm_neg,Complex.norm_natCast]
  exact hc

theorem enough (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, Control N d → ∃ D ⊆ original N,
      (N:ℝ) ≤ 8*D.card*L N ∧ flat N (err N (2*d+5)) D := by
  have hg : Tendsto (fun N : ℕ => (N:ℝ)/64) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (by norm_num)
  filter_upwards [hg.eventually interval,hg.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 2)] with N hi hx hl
  intro h
  let x := (N:ℝ)/64
  change 1 ≤ x at hx
  have he : x*64 = N := by unfold x; ring
  have hh : 32*x < N := by linarith
  refine ⟨block x,?_,?_,?_⟩
  · intro p hp
    obtain ⟨_,hu,hp'⟩ := (mem hx).mp hp
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp'.one_lt,by exact_mod_cast hu.trans_lt hh⟩,hp'⟩
  · linarith only [lower hx hh.le hi,he]
  intro q _ χ hq
  have hs : 1 ≤ root N := Real.one_le_sqrt.mpr (by linarith)
  have hp : 1 ≤ L N := by linarith
  unfold err
  split
  next hc =>
    subst χ
    refine (main_term hq hx).trans ?_
    have hw : 2 * L N ≤ L N ^ (2*d+5) := by
      exact (show 2*L N ≤ L N^2 by nlinarith).trans (pow_le_pow_right₀ hp (by omega))
    exact hw.trans (le_mul_of_one_le_left (by positivity) hs)
  next hc =>
    rw [sub_zero]
    exact (h x hx hh.le q χ hq hc).trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith))
      (pow_le_pow_right₀ hp (by omega)) (by positivity) (Real.sqrt_nonneg _))

end
end PrimeTest

/-!
# Separated prime intervals with injective products and factored character sums
-/
namespace PrimePair
open Filter Finset Real TwistLevels PrimeTest ResidueSwap TwistMask
open scoped Classical
noncomputable section

def mul (t : ℕ × ℕ) := t.1*t.2
def products (x y : ℝ) := (block x ×ˢ block y).image mul

theorem order {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y)
    {a : ℕ × ℕ} (ha : a ∈ block x ×ˢ block y) :
    a.1.Prime ∧ a.2.Prime ∧ a.1 < a.2 ∧ a.1 = (mul a).minFac := by
  obtain ⟨hm,hn⟩ := mem_product.mp ha
  obtain ⟨_,h₁,hp⟩ := (PrimeTest.mem hx).mp hm
  obtain ⟨h₂,_,hq⟩ := (PrimeTest.mem hy).mp hn
  have hl : a.1 < a.2 := by exact_mod_cast (h₁.trans_lt hs).trans h₂
  have hne : mul a ≠ 1 := by unfold mul; simp [hp.ne_one]
  have hp' := Nat.minFac_prime hne
  have hd := Nat.minFac_dvd (mul a)
  have hm' : (mul a).minFac ≤ a.1 := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
  refine ⟨hp,hq,hl,?_⟩
  rcases hp'.dvd_mul.mp hd with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h).symm
  · have := (Nat.prime_dvd_prime_iff_eq hp' hq).mp h
    omega

theorem unique {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y) :
    Set.InjOn mul ↑(block x ×ˢ block y) := by
  intro a ha b hb he
  obtain ⟨hp,_,_,h₁⟩ := order hx hy hs ha
  have h₂ := (order hx hy hs hb).2.2.2
  have hd : a.1 = b.1 := by rw [h₁,he,h₂.symm]
  refine Prod.ext hd (Nat.eq_of_mul_eq_mul_left hp.pos ?_)
  exact he.trans (by unfold mul; rw [hd])

theorem size {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y) :
    (products x y).card = (block x).card * (block y).card := by
  rw [products,card_image_of_injOn (unique hx hy hs),card_product]

theorem factor {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    test χ (products x y) = test χ (block x) * test χ (block y) := by
  unfold test products
  rw [sum_image (unique hx hy hs),sum_product,sum_mul_sum]
  simp only [mul,Nat.cast_mul,map_mul]

theorem props {N : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y)
    (he : 4096*x*y = N) {a : ℕ} (ha : a ∈ products x y) :
    (2 ≤ a ∧ 2*a < N ∧ ¬a.Prime) ∧ x < a.minFac ∧ (a.minFac:ℝ) ≤ 32*x := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  obtain ⟨hp,hq,_,hh⟩ := order hx hy hs ht
  obtain ⟨hd,hu,_⟩ := (PrimeTest.mem hx).mp (mem_product.mp ht).1
  have hv := ((PrimeTest.mem hy).mp (mem_product.mp ht).2).2.1
  rw [← hh]
  refine ⟨⟨hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos),?_,
    Nat.not_prime_mul hp.ne_one hq.ne_one⟩,hd,hu⟩
  have hw := mul_le_mul hu hv (by positivity) (by positivity)
  have hi : 2*((t.1:ℝ)*t.2) < N := by nlinarith
  exact_mod_cast hi

theorem uniform {N d : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 32*x < y)
    (he : 4096*x*y = N) (hl : 128 ≤ L N) (hb : y ≤ root N * L N)
    (hc : Control N d) :
    flat N (err N (2*d+4)) (products x y) := by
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
    have hA := mul_le_mul htx (main_term hq hy) (norm_nonneg _) (by positivity)
    have hB := mul_le_mul (main_term hq hx) hty (norm_nonneg _) (by positivity)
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

end
end PrimePair

/-!
# One layer below any prescribed fixed factor cutoff
-/
namespace PrimeLayer
open Filter Finset Real PrimeBand PrimePair PrimeTest TwistLevels TwistMask
open scoped Classical
noncomputable section

theorem roots : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem interval (a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ a*root N ∧
      8*(a*root N) ≤ (block (a*root N)).card*L N ∧
      (block (a*root N)).card*L N ≤ 256*(a*root N) := by
  have ht : Tendsto (fun N => a*root N) atTop atTop := roots.const_mul_atTop ha
  have ht' : Tendsto (fun N => 32*(a*root N)) atTop atTop := ht.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),ht.eventually TwistLevels.interval,
    ht'.eventually pi_bounds,roots.eventually (eventually_ge_atTop (32*a)),
    roots.eventually (eventually_ge_atTop (a^2)⁻¹)] with N hx hw hp h₁ h₂
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hs : (root N)^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hq : 32*(a*root N) ≤ N := by linarith only [hs,mul_le_mul_of_nonneg_right h₁ hr]
  have hk : root N ≤ (a*root N)^2 := by
    have hb := (inv_le_iff_one_le_mul₀ (by positivity : 0 < a^2)).mp h₂
    linarith only [mul_le_mul_of_nonneg_right hb hr]
  have hh : (N:ℝ) ≤ (a*root N)^4 := by
    rw [← hs,show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ hr hk 2
  exact ⟨hx,PrimeTest.lower hx hq hw,PrimeTest.upper hx hq hh hp.2⟩

def regular (N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ n ∈ S, 2 ≤ n ∧ 2*n < N ∧ ¬n.Prime

theorem layer {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, regular N A ∧
      (∀ n ∈ A, a*root N < n.minFac ∧ (n.minFac:ℝ) < r*root N) ∧
      ((N:ℝ) ≤ 64*A.card*L N^2) ∧ A.card*L N^2 ≤ 16*(N:ℝ) ∧
      (Control N d → flat N (err N (2*d+4)) A) := by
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
  filter_upwards [interval a ha,interval b hb',grow.eventually (eventually_ge_atTop 128),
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

end
end PrimeLayer

/-!
# Arbitrarily many fixed layers at a common exponent
-/
namespace PrimeStock
open Filter Finset Real PrimeLayer PrimeTest TwistLevels TwistMask TwistStock
  ResidueSwap
open scoped Classical
noncomputable section

theorem join {N : ℕ} {B C : ℝ} {S T : Finset ℕ} (hd : Disjoint S T)
    (hs : flat N B S) (ht : flat N C T) :
    flat N (B+C) (S ∪ T) := by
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
      (Control N d → flat N (j*err N (2*d+4)) A) := by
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

end
end PrimeStock

/-!
# Consequences of the original U4 statement

The first alternative is a theorem without a conjectural premise.
The square-root estimate in Cancellation is NOT assumed in that theorem.
Neither Published nor Cancellation is asserted.
-/
namespace PrimeInverse
open Filter Finset Real PrimeStock PrimeTest TwistLevels TwistBuild PairedBound
  PairedAsymptotic SemiprimeReduction SwapAveraging CharacterTransfer ResidueSwap
open scoped Classical
noncomputable section

def outlier (N d : ℕ) : Prop :=
  ∃ x : ℝ, 1 ≤ x ∧ 32*x ≤ N ∧
    ∃ q : ℕ, NeZero q ∧ ∃ χ : DirichletCharacter ℂ q, (q:ℝ) ≤ N ∧ χ ≠ 1 ∧
      Real.sqrt x * L N^d < ‖test χ (block x)‖

theorem outside_iff {N d : ℕ} : outlier N d ↔ ¬ Control N d := by
  unfold outlier Control
  push Not
  rfl

theorem test_or_swap (d : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ err N (2*d+15) →
      outlier N d ∨ ∃ D A, Shape N D A ∧ Tests ((2*d+16:ℕ):ℝ) N D A ∧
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
  exact Or.inl (outside_iff.mpr hc)

theorem consequence (h : Published) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → Control N d →
      err N (2*d+15) < ((representations N).card:ℝ) := by
  obtain ⟨k,_,hk⟩ := obstruction h (2*d+5)
  filter_upwards [hk,supply d k] with N hb hs
  exact fun he hc => hb he (hs hc)

theorem forced_outlier (h : Published) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → ((representations N).card:ℝ) ≤ err N (2*d+15) →
      outlier N d := by
  filter_upwards [consequence h d] with N hn
  exact fun he hr => outside_iff.mpr (fun hc => hr.not_gt (hn he hc))

def Cancellation : Prop := ∃ d : ℕ, ∀ᶠ N : ℕ in atTop, Control N d

def Abundance : Prop :=
  ∀ j : ℕ, ∀ᶠ N : ℕ in atTop, Even N →
    Real.sqrt N * (Real.log N)^j < ((representations N).card:ℝ)

theorem abundance (h : Published) (hc : Cancellation) : Abundance := by
  obtain ⟨d,hd⟩ := hc
  intro j
  filter_upwards [hd,consequence h (d+j),grow.eventually (eventually_ge_atTop 1)]
    with N ht hu hl
  intro he
  have hx : Control N (d+j) := by
    intro x h₁ h₂ q _ χ hq hχ
    exact (ht x h₁ h₂ q χ hq hχ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) (Real.sqrt_nonneg _))
  refine lt_of_le_of_lt ?_ (hu he hx)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) (Real.sqrt_nonneg _)

theorem asymptotic_goldbach (h : Published) (hc : Cancellation) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  filter_upwards [abundance h hc 0] with N hn
  intro he
  have hv : 0 < (representations N).card := by
    exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ Real.sqrt N * Real.log N^0) (hn he)
  obtain ⟨p,hp⟩ := card_pos.mp hv
  obtain ⟨hm,hq⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  exact ⟨p,N-p,hb,hq,Nat.add_sub_of_le (mem_Ioo.mp ha).2.le⟩

theorem refutation_criterion (d : ℕ)
    (h : ∃ᶠ N : ℕ in atTop, Even N ∧ Control N d ∧
      ((representations N).card:ℝ) ≤ err N (2*d+15)) : ¬ Published := by
  intro ht
  obtain ⟨N,⟨he,hc,hr⟩,hn⟩ := (h.and_eventually (consequence ht d)).exists
  exact hr.not_gt (hn he hc)

theorem sufficient
    (h : ∀ B : ℝ, ∀ᶠ N : ℕ in atTop, Even N →
      B*scale N < ((representations N).card:ℝ)) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,_,hb⟩ := ExplicitCertificates.representation_estimate hc
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h B,hb] with N hn hu
  intro he D A hs ht
  exact ((hn he).not_ge (hu he D A hs ht)).elim

end
end PrimeInverse
