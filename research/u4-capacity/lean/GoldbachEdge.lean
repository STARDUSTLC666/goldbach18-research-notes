import GoldbachPairs

/-!
# Distinct exceptional conductors immediately above the square root

EdgeCount.alternative is unconditional. EdgeCount.uniform assumes both U4 and a prime sum estimate.
Neither of those assumptions is proved here.
-/

/-!
# The signed real rows for weighted discrepancies
-/
namespace EdgeRows
open Finset Real RoundApply RoundTests SwapAveraging GlobalRows TwistLevels
  PrimitiveTests ResidueSwap SemiprimeReduction
open scoped Classical
noncomputable section

def moment (S : Finset ℕ) (z f : ℕ → ℝ) := ∑ i ∈ S, z i * f i

def matchRows (N : ℕ) (z : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ f ∈ rows (Q N), moment (Ioo 1 N) z f - ∑ i ∈ original N, f i ≤ E

theorem project {N : ℕ} (hn : 1 ≤ root N)
    {A D : Finset ℕ} {w v : ℕ → ℝ} {E : ℝ}
    (ht : close (root N) E A D w v) {f : ℕ → ℝ} (hf : f ∈ rows (Q N)) :
    |moment A w f - moment D v f| ≤ E := by
  have key (g : ℕ → ℂ) (hg : g ∈ family (Q N)) :
      ‖(∑ n ∈ A, (w n:ℂ)*g n) - ∑ n ∈ D, (v n:ℂ)*g n‖ ≤ E := by
    rcases mem_insert.mp hg with rfl|hh
    · simp only [mul_one,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs]
      exact totals hn ht
    obtain ⟨q,hq,hg'⟩ := mem_biUnion.mp hh
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    rw [testsAt,dite_eq_left (inferInstance : NeZero q)] at hg'
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hg'
    exact ht q χ ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (mem_Icc.mp hq).2)
  obtain ⟨g,hg,h⟩ := mem_biUnion.mp hf
  have hr := (Complex.abs_re_le_norm _).trans (key g hg)
  have hi := (Complex.abs_im_le_norm _).trans (key g hg)
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hr hi
  simp only [signs,mem_insert,mem_singleton] at h
  unfold moment
  rcases h with rfl|rfl|rfl|rfl
  · exact hr
  · simp only [mul_neg,sum_neg_distrib,neg_sub_neg,abs_sub_comm]
    exact hr
  · exact hi
  simp only [mul_neg,sum_neg_distrib,neg_sub_neg]
  rwa [abs_sub_comm]

theorem multiples {N : ℕ} {z : ℕ → ℝ} {E : ℝ}
    (ht : matchRows N z E) {p : ℕ} (hp : p.Prime) (hq : (p:ℝ) ≤ root N) :
    ∑ i ∈ (Ioo 1 N).filter (fun i => p ∣ i), z i ≤ 1 + 2*E := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf : (fun _ : ℕ => (1:ℂ)) ∈ family (Q N) := mem_insert_self _ _
  have hc := ht (fun _ => 1) (mem_biUnion.mpr ⟨_,hf,by simp [signs,funext_iff]⟩)
  let χ := (1 : DirichletCharacter ℂ p)
  have hg := contains ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hq) χ
  let f := fun n : ℕ => -(χ (n : ZMod p)).re
  have h := ht f (mem_biUnion.mpr ⟨_,hg,by simp [f,signs]⟩)
  have hid (n : ℕ) : 1 + f n = if p ∣ n then 1 else 0 := by
    have h₀ : IsUnit (n : ZMod p) ↔ ¬ p ∣ n := by
      rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    by_cases hd : p ∣ n
    · simp [f,hd,MulChar.map_nonunit χ (mt h₀.mp (not_not.mpr hd))]
    simp [f,χ,hd,MulChar.one_apply (h₀.mpr hd)]
  have h₁ : moment (Ioo 1 N) z (fun _ => 1) + moment (Ioo 1 N) z f =
      ∑ i ∈ (Ioo 1 N).filter (fun i => p ∣ i), z i := by
    simp only [moment,← sum_add_distrib,← mul_add,hid]
    simp only [mul_ite,mul_one,mul_zero,sum_filter]
  have h₂ : (∑ _i ∈ original N, (1:ℝ)) + (∑ i ∈ original N, f i) ≤ 1 := by
    have hs : (original N).filter (fun i => p ∣ i) ⊆ {p} := by
      intro i hi
      obtain ⟨hm,hd⟩ := mem_filter.mp hi
      exact mem_singleton.mpr (((mem_filter.mp hm).2.eq_one_or_self_of_dvd _ hd).resolve_left hp.ne_one).symm
    rw [← sum_add_distrib]
    simp only [hid,sum_boole]
    exact_mod_cast (card_le_card hs).trans_eq (card_singleton _)
  linarith only [h,hc,h₁,h₂]

end
end EdgeRows

/-!
# Changing a feasible set only where the complementary number has a small prime divisor
-/
namespace EdgeBlend
open Finset GlobalPairs GlobalChanges GlobalRows SwapAveraging RoundApply RoundTests
  TwistLevels TwistMask TwistBoost EdgeRows
open scoped Classical
noncomputable section

def flag (S : Finset ℕ) (i : ℕ) : ℝ := if i ∈ S then 1 else 0

def blend (N : ℕ) (S A D : Finset ℕ) (u : ℕ → ℝ) (v : ℝ) (i : ℕ) :=
  (1-u i)*flag S i + u i*(flag (original N) i + flag A i - v*flag D i)

theorem bounded {N : ℕ} {A D : Finset ℕ} (ha : ∀ a ∈ A, ¬a.Prime)
    (hd : D ⊆ original N) (S : Finset ℕ) {u : ℕ → ℝ} {v : ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    blend N S A D u v i ∈ Set.Icc (0:ℝ) 1 := by
  have hS : flag S i ∈ Set.Icc (0:ℝ) 1 := by unfold flag; split <;> simp
  have h : flag (original N) i + flag A i - v*flag D i ∈ Set.Icc (0:ℝ) 1 := by
    have hp : i ∈ original N → i ∉ A := fun h hi => ha i hi (mem_filter.mp h).2
    have hD : i ∈ D → i ∈ original N := fun h => hd h
    obtain ⟨h₁,h₂⟩ := hv
    unfold flag
    rw [Set.mem_Icc]
    split_ifs <;> grind
  have h₁ := sub_nonneg.mpr (hu i).2
  have h₂ := (hu i).1
  refine ⟨add_nonneg (mul_nonneg h₁ hS.1) (mul_nonneg h₂ h.1),?_⟩
  exact (add_le_add (mul_le_of_le_one_right h₁ hS.2)
    (mul_le_of_le_one_right h₂ h.2)).trans_eq (sub_add_cancel _ _)

theorem identity {N : ℕ} {S A D : Finset ℕ} (hs : S ⊆ Ioo 1 N) (ha : A ⊆ Ioo 1 N)
    (hd : D ⊆ original N) (u : ℕ → ℝ) (v : ℝ) (f : ℕ → ℝ) :
    moment (Ioo 1 N) (blend N S A D u v) f =
      ((∑ i ∈ S, f i) - moment S u f) + moment (original N) u f +
       (moment A u f - moment D (fun n => u n*v) f) := by
  have hP : original N ⊆ Ioo 1 N := filter_subset _ _
  have h (X : Finset ℕ) (hX : X ⊆ Ioo 1 N) (g : ℕ → ℝ) :
      (∑ i ∈ Ioo 1 N, flag X i*g i) = ∑ i ∈ X, g i := by
    simp only [flag,ite_mul,one_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hX]
  unfold moment
  rw [← h S hs,← h S hs,← h _ hP,← h A ha,← h D (hd.trans hP)]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold blend
  ring

theorem mass_gain {N : ℕ} {S A D : Finset ℕ} (hs : S ⊆ Ioo 1 N) (ha : A ⊆ Ioo 1 N)
    (hn : ∀ a ∈ A, ¬a.Prime) (hd : D ⊆ original N) {u : ℕ → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (v : ℝ) :
    moment (Ioo 1 N) (blend N S A D u v) bad ≤ -mass A u := by
  have hp (X : Finset ℕ) (hx : X ⊆ original N) (g : ℕ → ℝ) : moment X g bad = 0 :=
    sum_eq_zero fun i hi => by rw [bad,ite_eq_left (mem_filter.mp (hx hi)).2,mul_zero]
  have he : moment A u bad = -mass A u := by
    rw [moment,mass,← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [bad,hn i hi]
  have hh : (∑ i ∈ S, bad i) ≤ moment S u bad := by
    refine sum_le_sum fun i _ => ?_
    unfold bad
    split
    · simp
    linarith only [(hu i).2]
  rw [identity hs ha hd,hp _ Subset.rfl,hp _ hd,he]
  linarith only [hh]

theorem rows {N : ℕ} {S A D : Finset ℕ} (hs : S ⊆ Ioo 1 N) (ha : A ⊆ Ioo 1 N)
    (hd : D ⊆ original N) (hn : 1 ≤ root N) {u : ℕ → ℝ} {v E : ℝ}
    (h₁ : small N S E)
    (h₂ : close (root N) E S (original N) u u)
    (h₃ : close (root N) E A D u (fun n => u n*v)) :
    matchRows N (blend N S A D u v) (3*E) := by
  intro f hf
  rw [identity hs ha hd]
  linarith only [h₁ _ hf,(abs_le.mp (project hn h₂ hf)).1,(abs_le.mp (project hn h₃ hf)).2]

def excluded (P : Finset ℕ) (n : ℕ) := ∃ p ∈ P, p ∣ n

theorem supported {N : ℕ} {S : Finset ℕ} (hs : admissible N S)
    (A D P : Finset ℕ) (v : ℝ) (t : ℕ) :
    let u := fun i => boost t (avg N P i)
    let z := blend N S A D u v
    ∀ x < N, ∀ y < N, x+y=N → z x ≠ 0 → z y ≠ 0 → excluded P x ∨ excluded P y := by
  intro u z
  have h (x y : ℕ) (he : x+y=N) (hz : z x ≠ 0) (hy : ¬ excluded P y) : x ∈ S := by
    have hf (p : ℕ) (hp : p ∈ P) : hit N p x = 0 := by
      unfold hit
      simp only [ZMod.natCast_eq_natCast_iff]
      refine ite_eq_right (fun h' => hy ⟨p,hp,?_⟩)
      have h'' := (Nat.modEq_iff_dvd' (show x ≤ N by omega)).mp h'.symm
      rwa [show N-x=y by omega] at h''
    have hu : u x = 0 := by unfold u; rw [avg,sum_eq_zero hf,zero_div,zero]
    by_contra hx
    exact hz (by simp [z,blend,flag,hu,hx])
  intro x _ y _ he hx hy
  by_contra! hz
  exact hs.2 _ (h x y he hx hz.2) _ (h y x (by omega) hy hz.1) he

end
end EdgeBlend

/-!
# The cost of removing all multiples of the auxiliary primes
-/
namespace EdgeRemove
open Finset GlobalPairs GlobalCertificate GlobalRows GlobalChanges EdgeBlend EdgeRows
  SwapAveraging TwistLevels
open scoped Classical
noncomputable section

def clean (P : Finset ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ := if excluded P i then 0 else z i

theorem cleanup {N : ℕ} {P : Finset ℕ} {z : ℕ → ℝ} {E : ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (ht : matchRows N z E)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ root N)
    {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    moment (Ioo 1 N) (clean P z) f - moment (Ioo 1 N) z f ≤ P.card * (1+2*E) := by
  have step (i : ℕ) (_ : i ∈ Ioo 1 N) :
      clean P z i*f i - z i*f i ≤ ∑ p ∈ P, if p ∣ i then z i else 0 := by
    have hn (p : ℕ) (_ : p ∈ P) : 0 ≤ if p ∣ i then z i else 0 := by
      split
      · exact (hz i).1
      exact le_rfl
    unfold clean
    split
    next he =>
      obtain ⟨p,hp',hd⟩ := he
      refine le_trans ?_ (single_le_sum hn hp')
      rw [ite_eq_left hd]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).1 (hz i).1]
    rw [sub_self]
    exact sum_nonneg hn
  rw [moment,moment,← sum_sub_distrib]
  refine (sum_le_sum step).trans ?_
  rw [sum_comm]
  have h (p : ℕ) (h₁ : p ∈ P) := multiples ht (hp p h₁).1 (hp p h₁).2
  simpa only [sum_filter,sum_const,nsmul_eq_mul] using sum_le_sum h

theorem dominated {N : ℕ} (hn : 4 ≤ N) {z : ℕ → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) {P : Finset ℕ}
    (h : ∀ x < N, ∀ y < N, x+y=N → z x ≠ 0 → z y ≠ 0 → excluded P x ∨ excluded P y)
    (f : ℕ → ℝ) :
    moment (Ioo 1 N) (clean P z) f ≤ peak N f := by
  let S := (Ioo 1 N).filter (fun i => 0 < clean P z i * f i)
  have pos (i : ℕ) (hi : i ∈ S) : z i ≠ 0 ∧ ¬ excluded P i := by
    have hh := (mem_filter.mp hi).2
    constructor
    · intro he
      simp [clean,he] at hh
    intro he
    simp [clean,he] at hh
  have hs : admissible N S := by
    refine ⟨filter_subset _ _,fun x hx y hy he => ?_⟩
    have hu (i : ℕ) (hi : i ∈ S) := (mem_Ioo.mp (mem_filter.mp hi).1).2
    exact (h x (hu x hx) y (hu y hy) he (pos x hx).1 (pos y hy).1).elim
      (pos x hx).2 (pos y hy).2
  refine le_trans ?_ (le_peak hn hs f)
  unfold S
  rw [moment,sum_filter]
  refine sum_le_sum fun i _ => ?_
  have h₁ : 0 ≤ clean P z i := by unfold clean; split; exact le_rfl; exact (hz i).1
  have h₂ : clean P z i ≤ 1 := by unfold clean; split; exact zero_le_one; exact (hz i).2
  split
  next hh =>
    have hp : 0 ≤ f i := by
      by_contra! hh'
      exact hh.not_ge (mul_nonpos_of_nonneg_of_nonpos h₁ hh'.le)
    exact mul_le_of_le_one_left hp h₂
  next hh => exact le_of_not_gt hh

theorem impossible {N : ℕ} (hn : 4 ≤ N) {z : ℕ → ℝ} {E B H : ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (ht : matchRows N z E) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ root N)
    (h : ∀ x < N, ∀ y < N, x+y=N → z x ≠ 0 → z y ≠ 0 → excluded P x ∨ excluded P y)
    (he : E + P.card * (1+2*E) < B)
    (hm : moment (Ioo 1 N) z bad + P.card * (1+2*E) < -H) :
    ¬ witness N (feature N) (target N B H) := by
  rintro ⟨w,hw,⟨j,hj⟩,hw'⟩
  let g := clean P z
  have hv (i : Index N) : moment (Ioo 1 N) g (feature N i) < target N B H i := by
    cases i with
    | none =>
      simp only [feature,target,g]
      linarith only [hm,cleanup hz ht hp bad_le]
    | some i =>
      simp only [feature,target,g]
      linarith only [ht _ i.property,he,cleanup hz ht hp (RoundTests.rows_bounded _ _ i.property)]
  have hh : 0 < ∑ i, w i * (target N B H i - moment (Ioo 1 N) g (feature N i)) := by
    refine lt_of_lt_of_le (mul_pos hj (sub_pos.mpr (hv j))) ?_
    exact single_le_sum (f:=fun i => w i * (target N B H i - moment (Ioo 1 N) g (feature N i)))
      (fun i _ => mul_nonneg (hw i) (sub_pos.mpr (hv i)).le) (mem_univ _)
  have hid : (∑ i, w i * (target N B H i - moment (Ioo 1 N) g (feature N i))) =
      (∑ i, w i * target N B H i) + moment (Ioo 1 N) g (combined w (feature N)) := by
    simp only [mul_sub,sum_sub_distrib,moment,combined,mul_neg,sum_neg_distrib,mul_sum]
    rw [sum_comm (s:=Ioo 1 N),sub_eq_add_neg]
    congr 2
    exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => mul_left_comm _ _ _
  rw [hid] at hh
  exact hh.not_ge ((add_le_add le_rfl (dominated hn hz h _)).trans hw')

end
end EdgeRemove

/-!
# Only an interval just above the square root is used
-/
namespace EdgeLevel
open Filter Real Finset TwistLevels TwistBoost LoadAlternative PairedAsymptotic
open scoped Classical
noncomputable section

def limit (N : ℕ) := root N * Real.exp (2*(ell N)^2)

theorem contains {N t : ℕ} {X : ℝ} (hl : 32 ≤ X) (hx : 32*X ≤ L N ^ 2) (ht : (4:ℝ)^t ≤ (ell N)^2)
    (he : 1 ≤ ell N) :
    root N * (32*X)^(2^t:ℕ) ≤ limit N := by
  have hp : 0 < X := by linarith
  have hu : ((2^t:ℕ):ℝ) ≤ ell N := by
    have hx : (((2^t:ℕ):ℝ))^2 = (4:ℝ)^t := by
      push_cast
      rw [← pow_mul,mul_comm,pow_mul]
      norm_num
    exact le_of_sq_le_sq (hx.trans_le ht) (by linarith)
  have hd : Real.log (32*X) ≤ 2*ell N := by
    have h := Real.log_le_log (by positivity : 0 < 32*X) hx
    rw [Real.log_pow] at h
    simpa [ell] using h
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ root N from Real.sqrt_nonneg _)
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_pow]
  linarith only [mul_le_mul hu hd (Real.log_nonneg (by linarith)) (by linarith)]

theorem below {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, limit N ≤ (N:ℝ) ^ ((1:ℝ)/2 + ε) := by
  filter_upwards [logpower 2 (2/ε),eventually_gt_atTop 0] with N hh hn
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [limit,root,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_sqrt hp.le,
    Real.log_exp,Real.log_rpow hp]
  have h : 2*ell N^2 ≤ Real.log N * ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hε] at hh
    exact hh
  linarith only [h]

theorem below_self : ∀ᶠ N : ℕ in atTop, limit N ≤ N := by
  filter_upwards [below (by norm_num : 0 < (1:ℝ)/2)] with N h
  rwa [show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one] at h

theorem price {N c : ℕ} (hl : 512 ≤ L N) (hn : 1 ≤ (N:ℝ))
    {X : ℝ} (hx : 32 ≤ X) (hx' : 512*X ≤ L N^2)
    {P : Finset ℕ} (hp : TwistStats.band N X P) :
    3*err N (c+10) + P.card*(1+2*(3*err N (c+10))) ≤ err N (c+12) := by
  have hL : 1 ≤ L N := by linarith
  have hu : P ⊆ Icc 1 ⌊32*X⌋₊ := fun p h =>
    mem_Icc.mpr ⟨(hp p h).1.pos,Nat.le_floor (hp p h).2.2.2⟩
  have hc : (P.card:ℝ) ≤ 32*X := by
    have hv : P.card ≤ ⌊32*X⌋₊ := by simpa [Nat.card_Icc] using card_le_card hu
    exact (Nat.cast_le.mpr hv).trans (Nat.floor_le (by linarith))
  have hh : 1 ≤ err N (c+10) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hn) (one_le_pow₀ hL)
  have hx : err N (c+12) = err N (c+10) * L N^2 := by
    unfold err
    rw [show c+12=c+10+2 by omega,pow_add,← mul_assoc]
  rw [hx]
  have hk : 3 + 224 * X ≤ L N ^ 2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hh),
    mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 1+2*(3*err N (c+10))),
    mul_le_mul_of_nonneg_right hh (show 0 ≤ X by linarith)]

end
end EdgeLevel

/-!
# Tracking the extra prime factor in every enlarged modulus
-/
namespace EdgeTrack
open Finset Real TwistLevels RoundApply RoundTests TwistBoost TwistMask
open scoped Classical
noncomputable section

def tagged (N : ℕ) (P : Finset ℕ) (q : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ q → (d:ℝ) ≤ root N ∨ ∃ p ∈ P, p ∣ d

theorem low {N q : ℕ} [NeZero q] (P : Finset ℕ) (h : (q:ℝ) ≤ root N) : tagged N P q :=
  fun _ hd => Or.inl ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) hd)).trans h)

theorem extend {N q p : ℕ} {P : Finset ℕ} (ht : tagged N P q) (hp : p.Prime) (hm : p ∈ P) :
    tagged N P (p*q) := by
  intro d hd
  by_cases h : p ∣ d
  · exact Or.inr ⟨p,hm,h⟩
  exact ht d ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

def checked (N : ℕ) (P : Finset ℕ) (Q E : ℝ) (A D : Finset ℕ) (w v : ℕ → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Q → tagged N P q →
    ‖weighted χ A w - weighted χ D v‖ ≤ E

theorem one {P : Finset ℕ} {N m : ℕ} [NeZero m] (hc : N.Coprime m)
    {Q E : ℝ} {A D : Finset ℕ} {w v : ℕ → ℝ}
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hle : ((m*q:ℕ):ℝ) ≤ Q)
    (ht : checked N P Q E A D w v) (hm : tagged N P (m*q)) :
    ‖weighted χ A (fun n => hit N m n * w n) -
      weighted χ D (fun n => hit N m n * v n)‖ ≤ E := by
  have hh := compare (N:=N) (fun ψ : DirichletCharacter ℂ m =>
    weighted (twist ψ χ) A w - weighted (twist ψ χ) D v) (fun ψ => ht _ (twist ψ χ) hle hm)
  simp_rw [mul_sub] at hh
  rw [sum_sub_distrib,restrict hc,restrict hc,← mul_sub,norm_mul,Complex.norm_natCast] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m))

theorem first_step {N : ℕ} {P : Finset ℕ} (hp : 0 < P.card)
    {B Q E : ℝ} (hP : ∀ p ∈ P, p.Prime ∧ N.Coprime p ∧ (p:ℝ) ≤ B)
    {A D : Finset ℕ} {w v : ℕ → ℝ} (h : checked N P (Q*B) E A D w v) :
    checked N P Q E A D (fun n => avg N P n * w n) (fun n => avg N P n * v n) := by
  intro q _ χ hq htag
  have hi (p : ℕ) (hh : p ∈ P) :
      ‖weighted χ A (fun n => hit N p n * w n) -
       weighted χ D (fun n => hit N p n * v n)‖ ≤ E := by
    obtain ⟨h₁,h₂,h₃⟩ := hP p hh
    have : NeZero p := ⟨h₁.ne_zero⟩
    exact one h₂ χ (by
      rw [Nat.cast_mul,mul_comm]
      exact mul_le_mul hq h₃ (by positivity) ((Nat.cast_nonneg _).trans hq)) h (extend htag h₁ hh)
  rw [formula,formula,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast hp : (0:ℝ)<P.card)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hi).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem second_step {N : ℕ} {P : Finset ℕ} {Q E H : ℝ} (he : 0 ≤ E) (hh : 1 ≤ H) {A D : Finset ℕ}
    {u w v : ℕ → ℝ}
    (h₁ : checked N P Q (H*E) A D (fun n => u n*w n) (fun n => u n*v n))
    (h₂ : checked N P Q (H*(H*E)) A D (fun n => u n*(u n*w n)) (fun n => u n*(u n*v n))) :
    checked N P Q (8*H^2*E) A D (fun n => 4*u n*(1-u n)*w n) (fun n => 4*u n*(1-u n)*v n) := by
  intro q _ χ hq ht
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
    (add_le_add (h₁ q χ hq ht) (h₂ q χ hq ht))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg (zero_le_one.trans hh) he)]

theorem propagate {N : ℕ} {P : Finset ℕ} (hp : 0 < P.card)
    {B : ℝ} (hb : 1 ≤ B) (hP : ∀ p ∈ P, p.Prime ∧ N.Coprime p ∧ (p:ℝ) ≤ B)
    {A D : Finset ℕ} (t : ℕ) {Q E : ℝ} (he : 0 ≤ E)
    {w v : ℕ → ℝ} (h : checked N P (Q*B^(2^t:ℕ)) E A D w v) :
    checked N P Q (cost t * E) A D
      (fun n => boost t (avg N P n)*w n) (fun n => boost t (avg N P n)*v n) := by
  induction t generalizing Q E w v with
  | zero =>
    simp only [pow_zero,pow_one] at h
    rw [show cost 0 = 1 by norm_num [cost],one_mul]
    exact first_step hp hP h
  | succ t ih =>
    rw [pow_succ 2 t,pow_mul,sq,← mul_assoc] at h
    have h₂ := ih he h
    have h₃ := ih (mul_nonneg (zero_le_one.trans (one_le t)) he) h₂
    have h₁ : checked N P Q (cost t*E) A D
        (fun n => boost t (avg N P n)*w n) (fun n => boost t (avg N P n)*v n) := by
      intro q _ χ hq ht
      exact h₂ q χ (hq.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hq)
        (one_le_pow₀ hb))) ht
    rw [cost_succ]
    exact second_step he (one_le t) h₁ h₃

end
end EdgeTrack

/-!
# Enlarging the swap on hit locations without reintroducing pairs
-/
namespace EdgeAmplify
open Filter Finset Real GlobalPairs GlobalRows RoundApply RoundTests TwistMask TwistBoost
  TwistLevels TwistStock SwapAveraging LoadAlternative PairedAsymptotic CharacterTransfer
  SemiprimeReduction EdgeRows EdgeBlend EdgeLevel
open scoped Classical
noncomputable section

def higher (N j : ℕ) (P S : Finset ℕ) : Prop :=
  EdgeTrack.checked N P (EdgeLevel.limit N) (err N j) S (original N) (fun _ => 1) (fun _ => 1)

theorem amplify (c : ℕ) {B r : ℝ} (hB : 0 ≤ B) (hr : 1 ≤ r) :
    ∀ᶠ N : ℕ in atTop, ∀ A D, Stock N c (512*(B+2)*r^2) A D →
      ∀ P, TwistStats.band N (r*L N) P → 2048*(ell N)^2 ≤ P.card →
      ∀ S, admissible N S → higher N c P S → large N (c+23) B := by
  filter_upwards [levels,estimates c,grow.eventually (eventually_ge_atTop (512*r)),
    below_self,power 2 1,
    RateUniform.parameter (c+12),separator_or_swap (c+12) B,eventually_ge_atTop 4]
    with N ht he hL hlim hsqrt hF hw hN
  intro A D h P hP hps S hs hs'
  rcases hw with hw|hw
  case inr => exact hw
  let k := 512*(B+2)
  have hk : 1 ≤ k := by unfold k; linarith
  obtain ⟨t,h₁,h₂,h₃,_,h₅⟩ := ht
  obtain ⟨hl,hn,hell,_,_,her,_,he₁,_⟩ := he
  have hpos : 0 < L N := by linarith
  let X := r*L N
  have hrp : 0 < r := by linarith
  have hsL : 512 ≤ L N := by linarith
  have hX : L N ≤ X := le_mul_of_one_le_left hpos.le hr
  have hX' : 512*X ≤ L N^2 := by
    unfold X
    linarith only [mul_le_mul_of_nonneg_right hL hpos.le]
  have hX'' : 32*X ≤ L N^2 := by linarith
  have hbig : (32*X)^2 ≤ (N:ℝ) := by
    rw [one_mul] at hsqrt
    exact (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 32*X) (hX''.trans hsqrt) 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg _))
  have hroot : 0 ≤ root N := Real.sqrt_nonneg _
  have hE : 0 ≤ err N c := by unfold err; positivity
  have hcard : 2048*(4:ℝ)^t ≤ P.card := by linarith
  have hp : 0 < P.card := by
    exact_mod_cast (show (0:ℝ) < P.card from lt_of_lt_of_le (by positivity) hcard)
  have hsmall : err N c ≤ (A.card:ℝ)/X^2 := by
    have hXpos : 0 < X := by linarith
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L N^2)
    unfold X
    unfold k at hk
    linarith only [mul_le_mul_of_nonneg_left he₁ (sq_nonneg r),h.large,
      le_mul_of_one_le_left (show 0 ≤ r^2*N by positivity) hk]
  let u := fun n => boost t (avg N P n)
  have hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1 := fun n => (bounds _ (TwistStats.avg_bounds _ _ n)).1
  have hy := TwistYield.lower hcard (h₂.trans hX) hbig hP h.left hsmall
  have hm : k*scale N ≤ 512*mass A u := by
    have hlarge : k*r*N ≤ A.card*L N^2 :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) (zero_le_one.trans hk))
        (Nat.cast_nonneg _)) h.large
    have hh := min_mass hpos (show 0 ≤ k*r by positivity) hlarge h₁
    have hy' : 4^t*(A.card:ℝ)/(128*L N) ≤ r*mass A u := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy hrp.le)
      unfold X
      field_simp
    apply le_of_mul_le_mul_left _ hrp
    linarith only [hh,hy']
  have hq := EdgeLevel.contains (by linarith : 32 ≤ X) hX'' h₃ hell
  have h₄ := hq.trans hlim
  obtain ⟨v,hv,hb⟩ := base h
  have hb' : close (root N * (32*X)^(2^t:ℕ)) (2*err N c) A D (fun _ => 1) (fun _ => v) :=
    fun q _ χ hq => hb q χ (hq.trans h₄)
  have hx (p : ℕ) (h : p ∈ P) : 1 ≤ p ∧ N.Coprime p ∧ (p:ℝ) ≤ 32*X :=
    ⟨(hP p h).1.pos,(hP p h).2.1,(hP p h).2.2.2⟩
  have hf := transfer hp (by linarith : 1 ≤ 32*X) hx t (by positivity) hb'
  simp only [mul_one] at hf
  have hg : close (Real.sqrt N) (err N (c+10)) A D u (fun n => u n*v) := by
    intro q _ χ hq
    exact (hf q χ hq).trans (by linarith only [her,mul_le_mul_of_nonneg_right h₅ hE])
  have hq' : root N ≤ root N * (32*X)^(2^t:ℕ) :=
    le_mul_of_one_le_right hroot (one_le_pow₀ (by linarith))
  have hS : EdgeTrack.checked N P (root N * (32*X)^(2^t:ℕ)) (2*err N c) S (original N)
      (fun _ => 1) (fun _ => 1) := by
    intro q _ χ hq'' htag
    exact (hs' q χ (hq''.trans hq) htag).trans (by linarith only [hE])
  have hT := EdgeTrack.propagate hp (by linarith : 1 ≤ 32*X)
    (fun p hh => ⟨(hP p hh).1,(hx p hh).2⟩) t (by positivity) hS
  simp only [mul_one] at hT
  have hM : close (root N) (err N (c+10)) S (original N) u u := by
    intro q _ χ hh
    exact (hT q χ hh (EdgeTrack.low P hh)).trans (by linarith only [her,mul_le_mul_of_nonneg_right h₅ hE])
  have hr : 1 ≤ root N := Real.one_le_sqrt.mpr hn
  have ho : close (root N) (err N c) S (original N) (fun _ => 1) (fun _ => 1) :=
    fun q _ χ hh => hs' q χ (hh.trans (hq'.trans hq)) (EdgeTrack.low P hh)
  have ho' : small N S (err N (c+10)) := by
    intro f hh
    have h'' := project hr ho hh
    simp only [moment,one_mul] at h''
    exact (le_abs_self _).trans (h''.trans (mono_err (by linarith) (by omega)))
  have ha : A ⊆ Ioo 1 N := by
    intro i hi
    obtain ⟨hh,h',_⟩ := h.products i hi
    exact mem_Ioo.mpr ⟨hh,by omega⟩
  have hn' := fun i hi => (h.products i hi).2.2
  have hmatch := EdgeBlend.rows hs.1 ha h.primes hr ho' hM hg
  have hbd := EdgeBlend.bounded hn' h.primes S hu hv
  have hgain := mass_gain hs.1 ha hn' h.primes hu v
  have hp' (p : ℕ) (hh : p ∈ P) : p.Prime ∧ (p:ℝ) ≤ root N :=
    ⟨(hP p hh).1,(hP p hh).2.2.2.trans (Real.le_sqrt_of_sq_le hbig)⟩
  have hc := price (c:=c) hsL hn (by linarith : 32 ≤ X) hX' hP
  obtain ⟨_,hscale,hcost,_⟩ := hF
  have h' : 0 < err N (c+12) := by
    have hu' : 0 < root N := by linarith
    unfold err
    positivity
  have h'' : 0 ≤ err N (c+10) := by unfold err; positivity
  exfalso
  refine EdgeRemove.impossible hN hbd hmatch hp' (supported hs A D P v t) ?_ ?_ hw
  · linarith only [hc,h']
  unfold k at hm
  linarith only [hgain,hm,hc,hcost,h',h'']

end
end EdgeAmplify

/-!
# Controlling the nonunits also for moduli above the square root
-/
namespace EdgeLoss
open Finset Real TwistLevels PrimitiveTests ResidueSwap CharacterTransfer
  SwapAveraging SemiprimeReduction UniformSieve
open scoped Classical
noncomputable section

def losses (q : ℕ) (S : Finset ℕ) := S.filter fun a => ¬ a.Coprime q

theorem induction_cost {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) :
    ‖test χ S - test χ.primitiveCharacter S‖ ≤ ((losses q S).card:ℝ) := by
  unfold test losses
  rw [← sum_sub_distrib,card_filter,Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro a _
  by_cases h : a.Coprime q
  · have he : χ.primitiveCharacter (a : ZMod χ.conductor) = χ (a : ZMod q) := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime
        (a:=(a:ℤ)) (Nat.isCoprime_iff_coprime.mpr h)
    simp [he,h]
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime a q).mp h),
        ite_eq_left h,Nat.cast_one,zero_sub,norm_neg]
    exact χ.primitiveCharacter.norm_le_one _

theorem count {N q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ N) :
    (q.primeFactors.card:ℝ) ≤ 2 * L N := by
  have hp : 2 ^ q.primeFactors.card ≤ q := by
    have h := Finset.prod_le_prod (s:=q.primeFactors) (f:=fun _ => (2:ℕ)) (g:=id)
      (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)
    simpa using h.trans (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))
  have ht := Real.log_le_log (by positivity) ((show (2:ℝ) ^ q.primeFactors.card ≤ (q:ℝ)
    by exact_mod_cast hp).trans hq)
  rw [Real.log_pow] at ht
  unfold L
  linarith only [ht,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) q.primeFactors.card)]

theorem bound {N q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ N) {A : Finset ℕ} {E : ℝ}
    (he : 0 ≤ E) (h : ∀ p : ℕ, p.Prime → ((A.filter (fun a => p ∣ a)).card:ℝ) ≤ E) :
    ((losses q A).card:ℝ) ≤ 2 * L N * E := by
  let F := fun p => A.filter (fun a => p ∣ a)
  have hs : losses q A ⊆ q.primeFactors.biUnion F := by
    intro a ha
    obtain ⟨hh,hc⟩ := mem_filter.mp ha
    obtain ⟨p,hp,hpa,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpq,NeZero.ne q⟩,
      mem_filter.mpr ⟨hh,hpa⟩⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
    (le_trans ?_ (mul_le_mul_of_nonneg_right (count hq) he))
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => h p (Nat.prime_of_mem_primeFactors hp)

theorem added {N j q : ℕ} [NeZero q] {D A : Finset ℕ} (hq : (q:ℝ) ≤ N)
    (hl : 1 ≤ L N) (hs : Shape N D A) (ht : Tests (j:ℝ) N D A) :
    ((losses q A).card:ℝ) ≤ 2 * L N * (err N j + 1) := by
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hh : root N ≤ err N j := le_mul_of_one_le_right hr (one_le_pow₀ hl)
  apply bound hq (by linarith)
  intro p hp
  by_cases h : (p:ℝ) ≤ root N
  · have hf := prime_fiber hp h (fun d hd => (hs.1 d hd).1) hs.2.2.1 (pass ht)
    rw [tolerance,Real.rpow_natCast] at hf
    exact hf
  have hu : A.filter (fun a => p ∣ a) ⊆ cell N p 0 := by
    intro a ha
    obtain ⟨ha,hpa⟩ := mem_filter.mp ha
    exact mem_cell.mpr ⟨(hs.2.1 a ha).2.1,Nat.mod_eq_zero_of_dvd hpa⟩
  have hv : (N:ℝ)/p ≤ root N := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]
    calc
      (N:ℝ) = root N * root N := by rw [← sq,root,Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ root N * p := mul_le_mul_of_nonneg_left (not_le.mp h).le hr
  exact (Nat.cast_le.mpr (card_le_card hu)).trans
    ((cell_bounds hp.pos).2.trans (by linarith))

theorem deleted {N q : ℕ} [NeZero q] {D : Finset ℕ} (hq : (q:ℝ) ≤ N)
    (hd : ∀ d ∈ D, d.Prime) : ((losses q D).card:ℝ) ≤ 2 * L N := by
  have hu : losses q D ⊆ q.primeFactors := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have hp := hd p hm
    exact Nat.mem_primeFactors.mpr ⟨hp,of_not_not (mt hp.coprime_iff_not_dvd.mpr hn),NeZero.ne q⟩
  exact (Nat.cast_le.mpr (card_le_card hu)).trans (count hq)

end
end EdgeLoss

/-!
# Only primitive nonprincipal discrepancies in the short range can obstruct the enlargement
-/
namespace EdgePrimitive
open Filter Finset Real TwistLevels EdgeTrack EdgeLoss CharacterTransfer
  SwapAveraging SemiprimeReduction ResidueSwap LoadAlternative RoundTests
open scoped Classical
noncomputable section

def wild (N j : ℕ) (D A : Finset ℕ) (p : ℕ) : Prop :=
  ∃ q : ℕ, NeZero q ∧ p ∣ q ∧ root N < q ∧ (q:ℝ) ≤ EdgeLevel.limit N ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧ err N j < ‖test χ A - test χ D‖

theorem recover {N j q : ℕ} [NeZero q] {D A P : Finset ℕ}
    (hl : 64 ≤ L N) (hn : 1 ≤ root N) (hu : EdgeLevel.limit N ≤ N)
    (hs : Shape N D A) (ht : Tests (j:ℝ) N D A)
    (hp : ∀ p ∈ P, ¬ wild N j D A p) (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ EdgeLevel.limit N) (htag : tagged N P q) :
    ‖test χ A - test χ D‖ ≤ err N (j+2) := by
  have hL : 1 ≤ L N := by linarith
  have hE : 1 ≤ err N j := one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ hL)
  have hA := (induction_cost χ A).trans (added (hq.trans hu) hL hs ht)
  have hD := (induction_cost χ D).trans (deleted (hq.trans hu) (fun d hd => (hs.1 d hd).1))
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc : (χ.conductor:ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hχ : ‖test χ.primitiveCharacter A - test χ.primitiveCharacter D‖ ≤ err N j := by
    by_cases h : (χ.conductor:ℝ) ≤ root N
    · have hh := ht _ χ.primitiveCharacter h
      rw [tolerance,Real.rpow_natCast] at hh
      exact hh
    have he : χ.primitiveCharacter ≠ 1 := by
      intro hx
      have hy := (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive
      rw [hx,DirichletCharacter.conductor_one] at hy
      exact h (by rw [← hy,Nat.cast_one]; exact hn)
    obtain ⟨p,hp',hd⟩ := (htag _ χ.conductor_dvd_level).resolve_left h
    by_contra! hh
    exact hp p hp' ⟨_,inferInstance,hd,not_le.mp h,hc.trans hq,χ.primitiveCharacter,
      χ.primitiveCharacter_isPrimitive,he,hh⟩
  have hind := norm_sub_le_of_le (norm_add_le_of_le hA hχ) hD
  rw [show test χ A - test χ.primitiveCharacter A +
      (test χ.primitiveCharacter A - test χ.primitiveCharacter D) -
      (test χ D - test χ.primitiveCharacter D) = test χ A - test χ D by abel] at hind
  refine hind.trans ?_
  rw [show err N (j+2) = err N j * L N ^ 2 by unfold err; rw [pow_add,← mul_assoc]]
  linarith only [mul_le_mul_of_nonneg_left hE (show 0 ≤ L N by linarith),
    mul_le_mul_of_nonneg_left (show 6 * L N + 1 ≤ L N^2 by nlinarith) (zero_le_one.trans hE)]

theorem higher {N j c : ℕ} {S P : Finset ℕ}
    (hl : 64 ≤ L N) (hn : 1 ≤ root N) (hu : EdgeLevel.limit N ≤ N)
    (hs : Shape N (original N \ S) (S \ original N))
    (ht : Tests (j:ℝ) N (original N \ S) (S \ original N))
    (hp : ∀ p ∈ P, ¬ wild N j (original N \ S) (S \ original N) p)
    (hj : j+2 ≤ c) : EdgeAmplify.higher N c P S := by
  intro q _ χ hq htag
  have h := (recover hl hn hu hs ht hp χ hq htag).trans (mono_err (by linarith) hj)
  unfold test at h
  rw [sum_sdiff_sub_sum_sdiff] at h
  simpa only [weighted,Complex.ofReal_one,one_mul] using h

end
end EdgePrimitive

/-!
# Auxiliary primes avoiding all prime divisors of any prescribed integer up to a fixed power of N
-/
namespace EdgeAvoid
open Filter Finset Real TwistLevels PrimeBand PrimeFamilies TruncatedProducts
open scoped Classical
noncomputable section

theorem many (k : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ N^k →
    ∃ P : Finset ℕ, TwistStats.band N (((k:ℝ)+1)*L N) P ∧
      2048*(ell N)^2 ≤ P.card ∧ ∀ p ∈ P, ¬ p ∣ m := by
  let r := (k:ℝ)+1
  have hr : 1 ≤ r := by unfold r; simp
  have hg : Tendsto (fun N => r*L N) atTop atTop := grow.const_mul_atTop (by linarith)
  filter_upwards [hg.eventually interval,grow.eventually (eventually_ge_atTop (32*r)),
    grow₂.eventually (eventually_gt_atTop 0),logpower 3 4096,eventually_ge_atTop 1]
    with N hi hl he hp hn
  intro m hm hm'
  let X := r*L N
  have hpos : 0 < L N := by linarith
  have hX : L N ≤ X := le_mul_of_one_le_left hpos.le hr
  have hx : 32 ≤ X := by linarith
  have hnm : 0 < N*m := Nat.mul_pos hn hm
  have hv := good.factors (N*m)
  have hlog : ∑ p ∈ (N*m).primeFactors, Real.log p ≤ X := by
    rw [← log_value hv]
    refine (Real.log_le_log (Nat.cast_pos.mpr hv.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hnm (Nat.prod_primeFactors_dvd (N*m))))).trans ?_
    refine (Real.log_le_log (Nat.cast_pos.mpr hnm)
      (Nat.cast_le.mpr (Nat.mul_le_mul_left N hm'))).trans ?_
    have hnp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul hnp.ne' (by positivity),Real.log_pow]
    unfold X r L
    exact le_of_eq (by ring)
  let P := PrimeBand.band X (32*X) \ (N*m).primeFactors
  have data (p : ℕ) (h : p ∈ P) : X < p ∧ (p:ℝ) ≤ 32*X ∧ p.Prime ∧ ¬ p ∣ N*m := by
    obtain ⟨hm,hh⟩ := mem_sdiff.mp h
    obtain ⟨h₁,h₂,h₃⟩ := (mem_band (by linarith) (by linarith)).mp hm
    exact ⟨h₁,h₂,h₃,fun hd => hh (Nat.mem_primeFactors.mpr ⟨h₃,hd,hnm.ne'⟩)⟩
  refine ⟨P,?_,?_,?_⟩
  · intro p h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := data p h
    exact ⟨h₃,(h₃.coprime_iff_not_dvd.mpr (fun hd => h₄ (dvd_mul_of_dvd_left hd m))).symm,h₁,h₂⟩
  · have h₂ : Real.log X ≤ 2*ell N := by
      have h : X ≤ L N^2 := by unfold X; nlinarith
      have hh := Real.log_le_log (by linarith) h
      rw [Real.log_pow] at hh
      simpa [ell] using hh
    have h₃ : X ≤ P.card * Real.log X := outside hx hi _ hlog
    apply le_of_mul_le_mul_right _ he
    linarith only [hX,hp,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) P.card)]
  intro p h hd
  exact (data p h).2.2.2 (dvd_mul_of_dvd_right hd N)

end
end EdgeAvoid

/-!
# An unconditional alternative with a growing number of different exceptional conductors
-/
namespace EdgeObstruction
open Filter Finset Real TwistLevels PrimeTest PrimeInverse EdgePrimitive CharacterTransfer
  SwapAveraging SemiprimeReduction ResidueSwap LoadAlternative
open scoped Classical
noncomputable section

def spike (N j : ℕ) (D A : Finset ℕ) (q : ℕ) : Prop :=
  NeZero q ∧ root N < q ∧ (q:ℝ) ≤ EdgeLevel.limit N ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧ err N j < ‖test χ A - test χ D‖

def escape (N j k : ℕ) : Prop :=
  ∀ D A, Shape N D A → Tests (j:ℝ) N D A →
    ∀ m : ℕ, 1 ≤ m → m ≤ N^k →
    ∃ q, spike N j D A q ∧ ∃ p : ℕ, p.Prime ∧ N.Coprime p ∧
      ((k:ℝ)+1)*L N < p ∧ (p:ℝ) ≤ 32*(((k:ℝ)+1)*L N) ∧ p ∣ q ∧ ¬ p ∣ m

theorem alternative (d j k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, outlier N d ∨ large N (2*(d+j)+5+23) B ∨ escape N j k := by
  let r := (k:ℝ)+1
  have hr : 1 ≤ r := by unfold r; simp
  filter_upwards [PrimeStock.supply (d+j) (512*(B+2)*r^2),
    EdgeAmplify.amplify (2*(d+j)+5) hB hr,EdgeLevel.below_self,EdgeAvoid.many k,
    grow.eventually (eventually_ge_atTop 64),eventually_ge_atTop 1] with N hw ha hu hm hl hn
  by_cases h : Control N d
  case neg => exact Or.inl (outside_iff.mpr h)
  right
  by_cases hb : large N (2*(d+j)+5+23) B
  · exact Or.inl hb
  right
  have hc : Control N (d+j) := by
    intro x h₁ h₂ q _ χ hq hχ
    exact (h x h₁ h₂ q χ hq hχ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ L N) (by omega))
        (Real.sqrt_nonneg _))
  obtain ⟨A₀,D₀,h₀⟩ := hw hc
  intro D A hs ht m h₁ h₂
  obtain ⟨P,hP,hps,hpm⟩ := hm m h₁ h₂
  obtain ⟨S,hS,rfl,rfl,_⟩ := GlobalChanges.recover hs
  have hh : ∃ p ∈ P, wild N j (original N \ S) (S \ original N) p := by
    by_contra! hh
    have hroot : 1 ≤ root N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    exact hb (ha A₀ D₀ h₀ P hP hps S hS (EdgePrimitive.higher hl hroot hu hs ht hh (by omega)))
  obtain ⟨p,hp,q,hq,hd,hr',hl',hχ⟩ := hh
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hP p hp
  exact ⟨q,⟨hq,hr',hl',hχ⟩,p,h₃,h₄,h₅,h₆,hd,hpm p hp⟩

theorem required (h : Published) (d j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → Control N d → escape N j k := by
  obtain ⟨B,hB,hu⟩ := upper h (2*(d+j)+5+23)
  filter_upwards [hu,alternative d j k hB.le] with N hv ha
  intro he hc
  exact (ha.resolve_left (fun ht => outside_iff.mp ht hc)).resolve_left (hv he)

theorem uniform (h : Published) (hs : Cancellation) (j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → escape N j k := by
  obtain ⟨d,hd⟩ := hs
  filter_upwards [hd,required h d j k] with N hc hu
  exact fun he => hu he hc

theorem refutation (d j k : ℕ)
    (h : ∃ᶠ N : ℕ in atTop, Even N ∧ Control N d ∧ ¬ escape N j k) : ¬ Published := by
  intro ht
  obtain ⟨N,⟨he,hc,hr⟩,hn⟩ := (h.and_eventually (required ht d j k)).exists
  exact hr (hn he hc)

end
end EdgeObstruction

/-!
# Counting distinct conductors and allowing arbitrary real test exponents
-/
namespace EdgeCount
open Filter Finset Real TwistLevels EdgeObstruction PrimeTest PrimeInverse CharacterTransfer
  SwapAveraging SemiprimeReduction ResidueSwap LoadAlternative
open scoped Classical
noncomputable section

def conductors (N j : ℕ) (D A : Finset ℕ) := (Icc 1 N).filter (spike N j D A)

theorem many {N j k : ℕ} (hn : 1 ≤ N) (hu : EdgeLevel.limit N ≤ N) (he : escape N j k)
    {D A : Finset ℕ} (hs : Shape N D A) (ht : Tests (j:ℝ) N D A) :
    k < (conductors N j D A).card := by
  let U := conductors N j D A
  let m := ∏ q ∈ U, q
  have hm : 0 < m := by
    unfold m
    refine Finset.prod_pos fun i hi => ?_
    exact (mem_Icc.mp (mem_filter.mp hi).1).1
  by_contra! hh
  have hm' : m ≤ N^k := by
    have h₁ : m ≤ ∏ _q ∈ U, N :=
      Finset.prod_le_prod (fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).2)
    rw [prod_const] at h₁
    exact h₁.trans (Nat.pow_le_pow_right hn hh)
  obtain ⟨q,hq,p,_,_,_,_,hd,hp⟩ := he D A hs ht m hm hm'
  have : NeZero q := hq.1
  have hmem : q ∈ U := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨NeZero.pos q,Nat.cast_le.mp (hq.2.2.1.trans hu)⟩,hq⟩
  exact hp (hd.trans (dvd_prod_of_mem (fun i : ℕ => i) hmem))

theorem upgrade {N j : ℕ} {D A : Finset ℕ} {C : ℝ} (hl : 1 ≤ L N) (hj : C ≤ j)
    (ht : Tests C N D A) : Tests (j:ℝ) N D A := by
  intro q _ χ hq
  exact (ht q χ hq).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl hj) (Real.sqrt_nonneg _))

theorem alternative (d j k : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, outlier N d ∨ large N (2*(d+j)+5+23) B ∨
      ∀ (C : ℝ), C ≤ j → ∀ D A, Shape N D A → Tests C N D A →
        k < (conductors N j D A).card := by
  filter_upwards [EdgeObstruction.alternative d j k hb,EdgeLevel.below_self,
    grow.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with N h hu hl hn
  exact h.imp_right fun h' => h'.imp_right fun he _ hj _ _ hs ht =>
    many hn hu he hs (upgrade hl hj ht)

theorem required (h : Published) (d j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → Control N d →
      ∀ (C : ℝ), C ≤ j → ∀ D A, Shape N D A → Tests C N D A →
        k < (conductors N j D A).card := by
  obtain ⟨B,hB,hu⟩ := upper h (2*(d+j)+5+23)
  filter_upwards [hu,alternative d j k hB.le] with N hv ha
  intro he hc
  exact (ha.resolve_left (fun ht => outside_iff.mp ht hc)).resolve_left (hv he)

theorem uniform (h : Published) (hs : Cancellation) (j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (C : ℝ), C ≤ j → ∀ D A, Shape N D A → Tests C N D A →
        k < (conductors N j D A).card := by
  obtain ⟨d,hd⟩ := hs
  filter_upwards [hd,required h d j k] with N hc hu
  exact fun he => hu he hc

theorem beyond (h : Published) (hc : Cancellation) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (C : ℝ), C ≤ j → ∀ D A, Shape N D A → Tests C N D A →
        ∃ q : ℕ, NeZero q ∧ root N < q ∧ (q:ℝ) ≤ (N:ℝ)^((1:ℝ)/2+ε) ∧
          ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧
            err N j < ‖test χ A - test χ D‖ := by
  filter_upwards [uniform h hc j 0,EdgeLevel.below hε] with N ha hu
  intro he C hj D A hs ht
  obtain ⟨q,hq⟩ := card_pos.mp (ha he C hj D A hs ht)
  obtain ⟨_,hn,hl,hq,hχ⟩ := mem_filter.mp hq
  exact ⟨q,hn,hl,hq.trans hu,hχ⟩

end
end EdgeCount
