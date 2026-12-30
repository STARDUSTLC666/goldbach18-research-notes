import GoldbachMix

/-!
# A short common list of signed primitive character tests

JointSwap.alternative is unconditional. JointSwap.uniform assumes both U4 and a prime sum estimate.
Neither of those assumptions is proved here.
-/

/-!
# Feasible mixtures are closed under combining their probability spaces
-/
namespace JointConvex
open Finset TwistLevels SparseSample MixMean MixProfile MixSlots MixRound MixExact SwapAveraging
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def join (a b : ℝ) (u : ι → ℝ) (v : κ → ℝ) := Sum.elim (fun i => a*u i) (fun i => b*v i)

theorem prob {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {u : ι → ℝ} {v : κ → ℝ} (hu : distribution u) (hv : distribution v) :
    distribution (join a b u v) := by
  refine ⟨?_,?_⟩
  · rintro (i|i)
    · exact mul_nonneg ha (hu.1 i)
    exact mul_nonneg hb (hv.1 i)
  simp only [join,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← mul_sum,hu.2,hv.2,mul_one,he]

theorem eval {α : Type} (f : α → ℝ) (a b : ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (S : ι → α) (T : κ → α) :
    mean (join a b u v) (fun x => f (Sum.elim S T x)) =
      a * mean u (fun x => f (S x)) + b * mean v (fun x => f (T x)) := by
  simp only [mean,join,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]

theorem difference {a b : ℝ} (he : a+b=1) (u : ι → ℝ) (v : κ → ℝ)
    (S : ι → Finset ℕ) (T : κ → Finset ℕ) (N : ℕ) (f : ℕ → ℝ) :
    drift N (join a b u v) (Sum.elim S T) f =
      a * drift N u S f + b * drift N v T f := by
  unfold drift
  rw [eval (fun U => line U f)]
  linarith only [congrArg (fun z => z*line (original N) f) he]

theorem sublinear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (u : ι → ℝ) (v : κ → ℝ) (S : ι → Finset ℕ) (T : κ → Finset ℕ) (N : ℕ) :
    overflow N (join a b u v) (Sum.elim S T) ≤ a*overflow N u S + b*overflow N v T := by
  unfold overflow
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ : 0 ≤ spill N u S i := le_max_left _ _
  have h₂ : 0 ≤ spill N v T i := le_max_left _ _
  refine max_le (add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)) ?_
  have h₃ (j : ℕ) : occ (join a b u v) (Sum.elim S T) j = a*occ u S j + b*occ v T j :=
    eval (fun U => EdgeBlend.flag U j) a b u v S T
  rw [h₃,h₃]
  have hx : occ u S i + occ u S (N-i) - 1 ≤ spill N u S i := le_max_right _ _
  have hy : occ v T i + occ v T (N-i) - 1 ≤ spill N v T i := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,he]

theorem combine {N c : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {u : ι → ℝ} {v : κ → ℝ} {S : ι → Finset ℕ} {T : κ → Finset ℕ}
    (hs : compatible N c u S) (ht : compatible N c v T) :
    compatible N c (join a b u v) (Sum.elim S T) := by
  refine ⟨prob ha hb he hs.1 ht.1,?_,?_,?_⟩
  · rintro (i|i)
    · exact hs.2.1 i
    exact ht.2.1 i
  · intro f hf
    change drift N _ _ _ ≤ err N c
    rw [difference he]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hs.2.2.1 f hf) ha)
      (mul_le_mul_of_nonneg_left (ht.2.2.1 f hf) hb)).trans_eq (by rw [← add_mul,he,one_mul])
  exact (sublinear ha hb he u v S T N).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hs.2.2.2 ha)
      (mul_le_mul_of_nonneg_left ht.2.2.2 hb)).trans_eq (by rw [← add_mul,he,one_mul]))

end
end JointConvex

/-!
# Interchanging a mixture-dependent choice of a row with one fixed distribution of rows
-/
namespace JointDual
open Finset SparseSample MixMean MixProfile MixSlots MixRound MixExact JointConvex
open scoped Classical
noncomputable section
variable {κ : Type} [Fintype κ]

def possible (N c : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℝ) (S : ι → Finset ℕ), compatible N c u S

def forced (N c : ℕ) (F : κ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → ℝ) (S : ι → Finset ℕ), compatible N c u S →
    ∃ i, B ≤ drift N u S (F i)

def common (N c : ℕ) (F : κ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ w : κ → ℝ, distribution w ∧
    ∀ {ι : Type} [Fintype ι] (u : ι → ℝ) (S : ι → Finset ℕ), compatible N c u S →
      B ≤ mean w (fun i => drift N u S (F i))

theorem one {N c : ℕ} {F : κ → ℕ → ℝ} {B : ℝ} (he : possible N c)
    (h : forced N c F B) : common N c F B := by
  let A := {z : κ → ℝ | ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℝ) (S : ι → Finset ℕ),
    compatible N c u S ∧ ∀ j, z j = B - drift N u S (F j)}
  have hs : A.Nonempty := by
    obtain ⟨ι,hi,u,S,hu⟩ := he
    exact ⟨fun j => B-drift N u S (F j),ι,hi,u,S,hu,fun _ => rfl⟩
  have hc : Convex ℝ A := by
    rintro x ⟨ι,hi,u,S,hu,hx⟩ y ⟨τ,hτ,v,T,hv,hy⟩ a b ha hb hab
    refine ⟨ι ⊕ τ,inferInstance,join a b u v,Sum.elim S T,combine ha hb hab hu hv,?_⟩
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,hy,JointConvex.difference hab]
    linarith only [congrArg (fun x => x*B) hab]
  have hn : ∀ z ∈ A, ¬ ∀ i, 0 < z i := by
    rintro z ⟨ι,hi,u,S,hu,hz⟩ hh
    obtain ⟨i,hi⟩ := h u S hu
    exact (hh i).not_ge ((hz i).trans_le (sub_nonpos.mpr hi))
  obtain ⟨w,hw,hp,hsep⟩ := GlobalDual.separate hs hc hn
  have hpos : 0 < ∑ j, w j := sum_pos' (fun j _ => hw j)
    (by obtain ⟨j,hj⟩ := hp; exact ⟨j,mem_univ _,hj⟩)
  refine ⟨fun j => w j / ∑ t, w t,⟨fun j => div_nonneg (hw j) hpos.le,
    by rw [← Finset.sum_div,div_self hpos.ne']⟩,?_⟩
  intro ι hi u S hu
  have ht := hsep (fun j => B-drift N u S (F j)) ⟨ι,hi,u,S,hu,fun _ => rfl⟩
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at ht
  simp only [mean,div_mul_eq_mul_div,← Finset.sum_div]
  rw [le_div_iff₀ hpos]
  linarith only [ht]

end
end JointDual

/-!
# A common signed obstruction from primitive nonprincipal characters
-/
namespace JointHigh
open Finset Filter Real SparseSample MixProfile MixRound MixExact JointDual
  GlobalRepair SwapAveraging ResidueSwap TwistLevels RoundTests EdgeObstruction
open scoped Classical
noncomputable section

def allowed (N k m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ q : ℕ, NeZero q ∧ root N < q ∧ (q:ℝ) ≤ EdgeLevel.limit N ∧
    (∃ p : ℕ, p.Prime ∧ N.Coprime p ∧ ((k:ℝ)+1)*L N < p ∧
      (p:ℝ) ≤ 32*(((k:ℝ)+1)*L N) ∧ p ∣ q ∧ ¬ p ∣ m) ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧
      f ∈ signs (fun n => χ (n : ZMod q))

def menu (N k m : ℕ) := (rows N).filter (allowed N k m)

abbrev Index (N k m : ℕ) := ↥(menu N k m)
def row (N k m : ℕ) (i : Index N k m) := i.val

theorem bounded (N k m : ℕ) (i : Index N k m) (n : ℕ) : |row N k m i n| ≤ 1 :=
  rows_bounded _ _ (mem_filter.mp i.property).1 _

theorem detect {q : ℕ} (χ : DirichletCharacter ℂ q) {T P : Finset ℕ} {E : ℝ}
    (h : E < ‖test χ (T \ P) - test χ (P \ T)‖) :
    ∃ f ∈ signs (fun n => χ (n : ZMod q)), E < 2*(line T f - line P f) := by
  unfold test at h
  rw [sum_sdiff_sub_sum_sdiff] at h
  have hh := h.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  let g := fun n : ℕ => χ (n : ZMod q)
  by_contra! hn
  have h₁ := hn (fun n => (g n).re) (by simp [signs,g])
  have h₂ := hn (fun n => -(g n).re) (by simp [signs,g])
  have h₃ := hn (fun n => (g n).im) (by simp [signs,g])
  have h₄ := hn (fun n => -(g n).im) (by simp [signs,g])
  simp only [line,g,sum_neg_distrib] at h₁ h₂ h₃ h₄
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum] at hh
  rw [abs_eq_max_neg,abs_eq_max_neg] at hh
  simp only [max_def] at hh
  split_ifs at hh <;> linarith only [hh,h₁,h₂,h₃,h₄]

theorem force {N j k m : ℕ} (hn : 4 ≤ N) (hl : 64 ≤ L N) (hp : 2*(original N).card+3 < N)
    (hq : EdgeLevel.limit N ≤ N) (h : escape N (j+3) k)
    (hm : 1 ≤ m) (hm' : m ≤ N^k) :
    forced N j (row N k m) (2*err N (j+2)) := by
  intro ι _ u S hu
  obtain ⟨T,hs,ht,_,hf⟩ := make hn hl hp hu
  obtain ⟨q,⟨h₁,h₂,h₃,χ,hpr,hne,hd⟩,hx⟩ := h _ _ hs ht m hm hm'
  have : NeZero q := h₁
  obtain ⟨f,hsg,he⟩ := detect χ hd
  have hrow : f ∈ rows N :=
    mem_biUnion.mpr ⟨_,contains (Nat.cast_le.mp (h₃.trans hq)) χ,hsg⟩
  have hi : f ∈ menu N k m := mem_filter.mpr ⟨hrow,q,h₁,h₂,h₃,hx,χ,hpr,hne,hsg⟩
  refine ⟨⟨f,hi⟩,?_⟩
  change 2*err N (j+2) ≤ drift N u S f
  have hy : 0 ≤ err N (j+2) :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith : 0 ≤ L N) _)
  linarith only [he,hf f hrow,step hl (j+2),hy]

theorem universal {N j k : ℕ} (hn : 4 ≤ N) (hl : 64 ≤ L N) (hp : 2*(original N).card+3 < N)
    (hq : EdgeLevel.limit N ≤ N) (h : escape N (j+3) k) (he : possible N j) :
    ∀ m, 1 ≤ m → m ≤ N^k → common N j (row N k m) (2*err N (j+2)) :=
  fun _ hm hm' => JointDual.one he (force hn hl hp hq h hm hm')

end
end JointHigh

/-!
# A single integer sample for the whole family
-/
namespace JointSample
open Finset Real SparseSample SparseApprox MixMean MixProfile MixRound MixExact JointDual
  SwapAveraging
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def col (N : ℕ) (F : κ → ℕ → ℝ) (n : ℕ) (j : κ) :=
  if n ∈ original N then F j n else -F j n

def changed (N : ℕ) (S : Finset ℕ) := (original N \ S) ∪ (S \ original N)

def contrast (N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) := line S f - line (original N) f

theorem diff {N : ℕ} (F : κ → ℕ → ℝ) (w : κ → ℝ) (S : Finset ℕ) :
    ∑ n ∈ changed N S, mean w (col N F n) = -mean w (fun j => contrast N S (F j)) := by
  have hd : Disjoint (original N \ S) (S \ original N) :=
    disjoint_left.mpr fun i h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have each (j : κ) :
      ∑ n ∈ changed N S, col N F n j = -contrast N S (F j) := by
    have h₁ : ∑ n ∈ original N \ S, col N F n j = ∑ n ∈ original N \ S, F j n :=
      sum_congr rfl fun n hn => ite_eq_left (mem_sdiff.mp hn).1
    have h₂ : ∑ n ∈ S \ original N, col N F n j = ∑ n ∈ S \ original N, -F j n :=
      sum_congr rfl fun n hn => ite_eq_right (mem_sdiff.mp hn).2
    rw [changed,sum_union hd,h₁,h₂,sum_neg_distrib,← sub_eq_add_neg,sum_sdiff_sub_sum_sdiff]
    unfold contrast line
    ring
  simp only [mean]
  rw [sum_comm]
  simp_rw [← mul_sum,each,mul_neg,sum_neg_distrib]

theorem select {N m : ℕ} (hn : 4 ≤ N) (hm : 1 ≤ m) (hl : 2 ≤ Real.log N)
    (F : κ → ℕ → ℝ) (hf : ∀ j n, |F j n| ≤ 1) {v : κ → ℝ} (hv : distribution v) :
    ∃ t : κ → ℕ, (∑ j, t j) = m ∧
      ∀ S ⊆ Ioo 1 N, (m:ℝ) * mean v (fun j => contrast N S (F j)) ≤
        mean (counts t) (fun j => contrast N S (F j)) + N*radius m N := by
  let I := (Ioo 1 N).image (col N F)
  have hi (f : κ → ℝ) (hh : f ∈ I) (j : κ) : |f j| ≤ 1 := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp hh
    unfold col
    split
    · exact hf _ _
    rw [abs_neg]
    exact hf _ _
  have hc : (Ioo 1 N).card ≤ N := by rw [Nat.card_Ioo]; omega
  obtain ⟨t,ht,hh⟩ := sample hm hl hv I hi (card_image_le.trans hc)
  refine ⟨t,ht,fun S hs => ?_⟩
  have hsub : changed N S ⊆ Ioo 1 N :=
    union_subset (sdiff_subset.trans (filter_subset _ _)) (sdiff_subset.trans hs)
  have he := sum_le_sum (s:=changed N S) fun i hh' =>
    hh (col N F i) (mem_image_of_mem _ (hsub hh'))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,diff,diff] at he
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hr : 0 ≤ radius m N := mul_nonneg (by positivity) (Real.log_nonneg hN)
  linarith only [he,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hsub).trans hc)) hr]

theorem average (N : ℕ) (F : κ → ℕ → ℝ) (v : κ → ℝ)
    {u : ι → ℝ} (hu : distribution u) (S : ι → Finset ℕ) :
    mean u (fun x => mean v (fun j => contrast N (S x) (F j))) =
      mean v (fun j => drift N u S (F j)) := by
  rw [MixMean.exchange u v (fun x j => contrast N (S x) (F j))]
  unfold contrast drift
  simp_rw [MixMean.sub,MixMean.constant hu]

def listTest (N c m : ℕ) (F : κ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∃ t : κ → ℕ, (∑ j, t j) = m ∧
    ∀ {α : Type} [Fintype α] (u : α → ℝ) (S : α → Finset ℕ), compatible N c u S →
      (m:ℝ) * B < mean (counts t) (fun i => drift N u S (F i))

theorem compress {N c m : ℕ} (hn : 4 ≤ N) (hm : 1 ≤ m) (hl : 2 ≤ Real.log N)
    {F : κ → ℕ → ℝ} (hf : ∀ j n, |F j n| ≤ 1) {B H : ℝ}
    (h : common N c F H) (hc : (m:ℝ)*B + N*radius m N < m*H) :
    listTest N c m F B := by
  obtain ⟨v,hv,hh⟩ := h
  obtain ⟨t,ht,ha⟩ := select hn hm hl F hf hv
  refine ⟨t,ht,?_⟩
  intro α _ u S hu
  have h₁ := MixMean.monotone hu.1 (fun i => ha (S i) (hu.2.1 i))
  rw [MixMean.scalar,MixMean.add,MixMean.constant hu.1,average _ _ _ hu.1,
    average _ _ _ hu.1] at h₁
  linarith only [h₁,hc,mul_le_mul_of_nonneg_left (hh u S hu) (Nat.cast_nonneg (α:=ℝ) m)]

end
end JointSample

/-!
# A single short multiset of primitive tests works on the entire class
-/
namespace JointList
open Finset Filter Real SparseSample SparseApprox SparseLength MixProfile
  MixRound MixExact JointDual JointSample SwapAveraging TwistLevels RoundTests
  GlobalRepair PrimeTest PrimeInverse LoadAlternative SemiprimeReduction
open scoped Classical
noncomputable section

def checklist (N j r k : ℕ) : Prop :=
  let c := j+r+10
  possible N c → ∀ m, 1 ≤ m → m ≤ N^k →
    listTest N c (budget N r) (JointHigh.row N k m) (err N c)

theorem of_escape {N j r k : ℕ} (hn : 4 ≤ N) (hl : 64 ≤ L N) (hp : 2*(original N).card+3 < N)
    (hq : EdgeLevel.limit N ≤ N) (h : EdgeObstruction.escape N (j+r+10+3) k) :
    checklist N j r k := by
  intro he m hm hm'
  have hh := JointHigh.universal hn hl hp hq h he m hm hm'
  obtain ⟨hb,hcost⟩ := SparseLength.cost (k:=r) j hn hl
  refine compress hn hb (by exact (show (2:ℝ) ≤ 64 by norm_num).trans hl)
    (JointHigh.bounded N k m) hh ?_
  have ht : 0 < (budget N r:ℝ) := Nat.cast_pos.mpr hb
  have hr : 0 ≤ radius (budget N r) N := by
    unfold radius
    have : 0 < Real.log N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 64) hl
    positivity
  have hu := mono_err (N:=N) (a:=j+r+10) (b:=j+r+10+2) (by linarith) (by omega)
  linarith only [hcost,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hr,ht,
    mul_le_mul_of_nonneg_left hu ht.le]

theorem alternative (d j r k : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, outlier N d ∨ large N (2*(d+j+r)+54) B ∨ checklist N j r k := by
  filter_upwards [EdgeObstruction.alternative d (j+r+10+3) k hb,eventually_ge_atTop 4,
    grow.eventually (eventually_ge_atTop 64),GlobalRepair.enough,EdgeLevel.below_self]
    with N ha hn hl hp hq
  rw [show 2*(d+(j+r+10+3))+5+23=2*(d+j+r)+54 by omega] at ha
  exact ha.imp_right fun h => h.imp_right (of_escape hn hl hp hq)

theorem required (h : Published) (d j r k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → Control N d → checklist N j r k := by
  obtain ⟨B,hB,hu⟩ := LoadAlternative.upper h (2*(d+j+r)+54)
  filter_upwards [hu,alternative d j r k hB.le] with N hv ha
  intro he hc
  exact (ha.resolve_left (fun ht => outside_iff.mp ht hc)).resolve_left (hv he)

theorem uniform (h : Published) (hc : Cancellation) (j r k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → checklist N j r k := by
  obtain ⟨d,hd⟩ := hc
  filter_upwards [hd,required h d j r k] with N hm hh
  exact fun he => hh he hm

theorem refutation (d j r k : ℕ)
    (h : ∃ᶠ N : ℕ in atTop, Even N ∧ Control N d ∧ ¬ checklist N j r k) :
    ¬ Published := by
  intro ht
  obtain ⟨N,⟨he,hc,hr⟩,hn⟩ := (h.and_eventually (required ht d j r k)).exists
  exact hr (hn he hc)

end
end JointList

/-!
# Direct statements in the original variables, with a lower bound on successful entries
-/
namespace JointSwap
open Finset Filter Real SparseSample SparseLength MixProfile MixSlots MixRound MixExact
  JointDual JointSample GlobalChanges GlobalRows GlobalPairs SwapAveraging TwistLevels
  CharacterTransfer SemiprimeReduction PrimeTest PrimeInverse JointList LoadAlternative
open scoped Classical
noncomputable section

def valid (N c : ℕ) : Prop := ∃ D A, Shape N D A ∧ Tests (c:ℝ) N D A

def signal (D A : Finset ℕ) (f : ℕ → ℝ) := line A f - line D f

def hits {N k m : ℕ} (t : JointHigh.Index N k m → ℕ) (c : ℕ) (D A : Finset ℕ) :=
  ∑ i, if err N c / 2 < signal D A (JointHigh.row N k m i) then t i else 0

theorem bound {N k m : ℕ} {D A : Finset ℕ} (h : Shape N D A)
    (i : JointHigh.Index N k m) : signal D A (JointHigh.row N k m i) ≤ 2*D.card := by
  have hh (S : Finset ℕ) : |line S (JointHigh.row N k m i)| ≤ (S.card:ℝ) := by
    have hm := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s:=S) (fun n _ => JointHigh.bounded N k m i n))
    simpa [line] using hm
  have ha := (abs_le.mp (hh A)).2
  rw [← h.2.2.1] at ha
  unfold signal
  linarith only [ha,(abs_le.mp (hh D)).1]

theorem count {N c k m : ℕ} {D A : Finset ℕ} (h : Shape N D A)
    {t : JointHigh.Index N k m → ℕ} {b : ℕ} (ht : (∑ i, t i) = b)
    (he : 0 ≤ err N c)
    (hh : (b:ℝ)*err N c < mean (counts t) (fun i => signal D A (JointHigh.row N k m i))) :
    (b:ℝ)*err N c < 4*(D.card:ℝ)*hits t c D A := by
  have hu (i : JointHigh.Index N k m) (_ : i ∈ univ) :
      counts t i * signal D A (JointHigh.row N k m i) ≤
      (t i:ℝ)*(err N c/2) + 2*(D.card:ℝ)*
        (if err N c/2 < signal D A (JointHigh.row N k m i) then (t i:ℝ) else 0) := by
    unfold counts
    split
    · linarith only [mul_le_mul_of_nonneg_left (bound h i) (Nat.cast_nonneg (α:=ℝ) (t i)),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) (t i)) he]
    next hi =>
      simpa using mul_le_mul_of_nonneg_left (not_lt.mp hi) (Nat.cast_nonneg (α:=ℝ) (t i))
  have hx := hh.trans_le (sum_le_sum hu)
  rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,ht,← mul_sum] at hx
  unfold hits
  push_cast
  linarith only [hx]

theorem embed {N c : ℕ} {S : Finset ℕ} (hs : admissible N S)
    (he : S.card = (original N).card) (ht : Tests (c:ℝ) N (original N \ S) (S \ original N)) :
    compatible N c (fun _ : Unit => 1) (fun _ => S) := by
  have h := of_test he ht (by unfold tolerance; positivity)
  rw [tolerance,Real.rpow_natCast] at h
  have hu : distribution (fun _ : Unit => 1) := by simp [distribution]
  refine ⟨hu,fun _ => hs.1,fun f hf => ?_,?_⟩
  · simpa [mean,line,err,root,L] using h f hf
  have hr : LoadPairs.relaxed N S := ⟨hs.1,fun i hi j hj h => (hs.2 i hi j hj h).elim⟩
  rw [restricted hu (fun _ => hr)]
  have hz : excess N (fun _ : Unit => 1) (fun _ => S) = 0 := by
    refine sum_eq_zero fun i _ => max_eq_left ?_
    simpa [net,mean] using MixProfile.safe hs i
  rw [hz]
  exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem single {N c : ℕ} (h : valid N c) : possible N c := by
  obtain ⟨D,A,hs,ht⟩ := h
  obtain ⟨S,hS,rfl,rfl,he⟩ := GlobalChanges.recover hs
  exact ⟨Unit,inferInstance,_,_,embed hS he ht⟩

def universal (N j r k : ℕ) : Prop :=
  let c := j+r+10
  let b := budget N r
  valid N c → ∀ m, 1 ≤ m → m ≤ N^k →
    ∃ t : JointHigh.Index N k m → ℕ, (∑ i, t i) = b ∧
      ∀ (C : ℝ), C ≤ c → ∀ D A, Shape N D A → Tests C N D A →
        (b:ℝ)*err N c < mean (counts t) (fun i => signal D A (JointHigh.row N k m i)) ∧
        (b:ℝ)*err N c < 4*(D.card:ℝ)*hits t c D A

theorem of_list {N j r k : ℕ} (hl : 1 ≤ L N) (h : checklist N j r k) :
    universal N j r k := by
  intro he m hm hm'
  obtain ⟨t,ht,hh⟩ := h (single he) m hm hm'
  refine ⟨t,ht,?_⟩
  intro C hc D A hs ha
  have hg : (budget N r:ℝ)*err N (j+r+10) <
      mean (counts t) (fun i => signal D A (JointHigh.row N k m i)) := by
    obtain ⟨S,hS,rfl,rfl,hsize⟩ := GlobalChanges.recover hs
    have hx := hh _ _ (embed hS hsize (EdgeCount.upgrade hl hc ha))
    have hf (f : ℕ → ℝ) : drift N (fun _ : Unit => 1) (fun _ => S) f =
        signal (original N \ S) (S \ original N) f := by
      unfold signal drift line
      rw [sum_sdiff_sub_sum_sdiff]
      simp [mean]
    simp_rw [hf] at hx
    exact hx
  exact ⟨hg,count hs ht (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)) hg⟩

theorem alternative (d j r k : ℕ) {B : ℝ} (hb : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, outlier N d ∨ large N (2*(d+j+r)+54) B ∨ universal N j r k := by
  filter_upwards [JointList.alternative d j r k hb,grow.eventually (eventually_ge_atTop 1)]
    with N ha hl
  exact ha.imp_right fun h => h.imp_right (of_list hl)

theorem required (h : Published) (d j r k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → Control N d → universal N j r k := by
  filter_upwards [JointList.required h d j r k,grow.eventually (eventually_ge_atTop 1)]
    with N ha hl
  exact fun he hc => of_list hl (ha he hc)

theorem uniform (h : Published) (hc : Cancellation) (j r k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → universal N j r k := by
  filter_upwards [JointList.uniform h hc j r k,grow.eventually (eventually_ge_atTop 1)]
    with N ha hl
  exact fun he => of_list hl (ha he)

end
end JointSwap
