import GoldbachEdge

/-!
# Mixtures of arbitrary sets and a smaller integer price range

MixExact.make recovers a true swap. MixRates.exact_cap is an equivalence.
The required uniform existence of prices is open.
-/

/-!
# Finite averages and a strict finite alternative
-/
namespace MixMean
open Finset SparseSample
open scoped Classical
noncomputable section
variable {ι κ : Type} [Fintype ι]

theorem add (u f g : ι → ℝ) :
    mean u (fun x => f x + g x) = mean u f + mean u g := by
  simp [mean,mul_add,sum_add_distrib]

theorem sub (u f g : ι → ℝ) :
    mean u (fun x => f x - g x) = mean u f - mean u g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem scalar (u f : ι → ℝ) (a : ℝ) :
    mean u (fun x => a * f x) = a * mean u f := by
  unfold mean
  simp_rw [mul_left_comm (u _) a]
  rw [mul_sum]

theorem constant {u : ι → ℝ} (hu : distribution u) (c : ℝ) :
    mean u (fun _ => c) = c := by
  rw [mean,← sum_mul,hu.2,one_mul]

theorem sums (u : ι → ℝ) (s : Finset κ) (f : ι → κ → ℝ) :
    mean u (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, mean u (fun x => f x i) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem monotone {u f g : ι → ℝ} (hu : distribution u) (h : ∀ x, f x ≤ g x) :
    mean u f ≤ mean u g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hu.1 x)

theorem lower {u f : ι → ℝ} {b : ℝ} (hu : distribution u) (h : ∀ x, b ≤ f x) :
    b ≤ mean u f := by
  exact (constant hu b).symm.trans_le (monotone hu h)

theorem upper {u f : ι → ℝ} {b : ℝ} (hu : distribution u) (h : ∀ x, f x ≤ b) :
    mean u f ≤ b := by
  exact (monotone hu h).trans_eq (constant hu b)

theorem unit (i : ι) : distribution (fun j => if i=j then 1 else 0) := by
  exact ⟨fun _ => by dsimp only; split <;> norm_num,by simp⟩

theorem at_unit (i : ι) (f : ι → ℝ) :
    mean (fun j => if i=j then 1 else 0) f = f i := by
  simp [mean]

theorem exchange [Fintype κ] (u : ι → ℝ) (v : κ → ℝ) (f : ι → κ → ℝ) :
    mean u (fun x => mean v (f x)) = mean v (fun y => mean u (fun x => f x y)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem game [Fintype κ] [Nonempty κ] (F : ι → κ → ℝ) (a : ℝ)
    (h : ∀ u : ι → ℝ, distribution u → ∃ j, a ≤ mean u (fun i => F i j)) :
    ∃ v : κ → ℝ, distribution v ∧ ∀ i, a ≤ mean v (F i) := by
  by_cases hi : Nonempty ι
  case neg =>
    obtain ⟨k⟩ := (inferInstance : Nonempty κ)
    exact ⟨_,unit k,fun i => (hi ⟨i⟩).elim⟩
  let A := {z : κ → ℝ | ∃ u : ι → ℝ, distribution u ∧
    ∀ j, z j = a - mean u (fun i => F i j)}
  obtain ⟨i⟩ := hi
  have hs : A.Nonempty := ⟨fun j => a - mean _ (fun i => F i j),_,unit i,fun _ => rfl⟩
  have hc : Convex ℝ A := by
    rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩ s t hs ht he
    refine ⟨fun i => s*u i+t*v i,⟨fun i => add_nonneg (mul_nonneg hs (hu.1 i))
      (mul_nonneg ht (hv.1 i)),?_⟩,?_⟩
    · rw [sum_add_distrib,← mul_sum,← mul_sum,hu.2,hv.2,mul_one,mul_one,he]
    intro j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,hy,mean,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
    linarith only [congrArg (fun z => z*a) he]
  have hn : ∀ z ∈ A, ¬ ∀ j, 0 < z j := by
    rintro z ⟨u,hu,hz⟩ hp
    obtain ⟨j,hj⟩ := h u hu
    exact (hp j).not_ge ((hz j).trans_le (sub_nonpos.mpr hj))
  obtain ⟨w,hw,hp,hh⟩ := GlobalDual.separate hs hc hn
  have hpos : 0 < ∑ j, w j := sum_pos' (fun j _ => hw j)
    (by obtain ⟨j,hj⟩ := hp; exact ⟨j,mem_univ _,hj⟩)
  refine ⟨fun j => w j / ∑ t, w t,⟨fun j => div_nonneg (hw j) hpos.le,
    by rw [← Finset.sum_div, div_self hpos.ne']⟩,?_⟩
  intro i
  have hu := hh (fun j => a - F i j) ⟨_,unit i,fun j => by rw [at_unit]⟩
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hu
  simp only [mean,div_mul_eq_mul_div,← Finset.sum_div]
  rw [le_div_iff₀ hpos]
  linarith only [hu]

end
end MixMean

/-!
# Averaged signed excess on the prime pairs
-/
namespace MixProfile
open Finset GlobalPairs LoadPairs GlobalRows GlobalCertificate SwapAveraging
  SparseSample MixMean LoadWeights
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def bias (N : ℕ) (S : Finset ℕ) (i : ℕ) : ℝ :=
  (if i ∈ twice N S then 1 else 0) - (if i ∈ absent N S then 1 else 0)

def gain (N : ℕ) (S : Finset ℕ) : ℝ := (S \ original N).card

def line (S : Finset ℕ) (f : ℕ → ℝ) := ∑ n ∈ S, f n

def surplus (N : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :=
  ∑ i ∈ pairs N, w i * bias N S i

def net (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (i : ℕ) :=
  mean u fun x => bias N (S x) i

def excess (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) :=
  ∑ i ∈ pairs N, max 0 (net N u S i)

def pooled (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (E : ℝ) : Prop :=
  ∀ f ∈ RoundTests.rows (Q N), mean u (fun x => line (S x) f) - line (original N) f ≤ E

theorem signed (N : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :
    surplus N w S = (∑ i ∈ twice N S, w i) - ∑ i ∈ absent N S, w i := by
  have h₁ : twice N S ⊆ pairs N := filter_subset _ _
  have h₂ : absent N S ⊆ pairs N := filter_subset _ _
  simp only [surplus,bias,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    sum_ite_mem,inter_eq_right.mpr h₁,inter_eq_right.mpr h₂]

theorem endpoints {N i : ℕ} (hi : i ∈ pairs N) (S : Finset ℕ) :
    bias N S i = (if i ∈ S then 1 else 0) + (if N-i ∈ S then 1 else 0) - 1 := by
  simp only [bias,twice,absent,mem_filter,hi,true_and]
  by_cases h : i ∈ S <;> by_cases h' : N-i ∈ S <;> simp [h,h']

theorem safe {N : ℕ} {S : Finset ℕ} (hs : admissible N S) (i : ℕ) :
    bias N S i ≤ 0 := by
  have h : i ∉ twice N S := by
    intro hi
    obtain ⟨hh,ha,hb⟩ := mem_filter.mp hi
    have := slot (mem_filter.mp hh).1
    exact hs.2 i ha (N-i) hb (by omega)
  simp only [bias,ite_eq_right h]
  split <;> norm_num

theorem linear (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (w : ℕ → ℝ) :
    mean u (fun x => surplus N w (S x)) = ∑ i ∈ pairs N, w i * net N u S i := by
  unfold surplus net
  rw [MixMean.sums]
  exact sum_congr rfl fun i _ => MixMean.scalar _ _ _

theorem dominated {N : ℕ} (u : ι → ℝ) (S : ι → Finset ℕ) {w : ℕ → ℝ} {J : ℝ}
    (hw : ∀ i ∈ pairs N, w i ∈ Set.Icc (0:ℝ) J) :
    mean u (fun x => surplus N w (S x)) ≤ J * excess N u S := by
  rw [linear,excess,mul_sum]
  refine sum_le_sum fun i hi => ?_
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw i hi).1).trans
    (mul_le_mul_of_nonneg_right (hw i hi).2 (le_max_left _ _))

theorem nonneg (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) : 0 ≤ excess N u S :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem maximum (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) :
    ∃ U ⊆ pairs N, excess N u S = ∑ i ∈ U, net N u S i := by
  refine ⟨(pairs N).filter (fun i => 0 < net N u S i),filter_subset _ _,?_⟩
  rw [excess,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  next h => exact max_eq_right h.le
  next h => exact max_eq_left (not_lt.mp h)

theorem small_total {N : ℕ} {u : ι → ℝ} (hu : distribution u) (S : ι → Finset ℕ) :
    excess N u S ≤ (pairs N).card := by
  have ht (i : ℕ) : max 0 (net N u S i) ≤ 1 := by
    refine max_le zero_le_one (MixMean.upper hu fun x => ?_)
    unfold bias
    split_ifs <;> norm_num
  simpa [excess] using sum_le_sum (s:=pairs N) (fun i _ => ht i)

end
end MixProfile

/-!
# An exact alternative at a fixed target with arbitrary individual demands
-/
namespace MixChoice
open Finset LoadPairs SparseSample MixMean MixProfile
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

abbrev Menu (N : ℕ) := ↥((pairs N).powerset)

def mask {N : ℕ} (J : ℝ) (U : Menu N) (i : ℕ) := if i ∈ U.val then J else 0

theorem mixture {N : ℕ} (v : Menu N → ℝ) (J : ℝ) (S : Finset ℕ) :
    surplus N (fun i => mean v (fun U => mask J U i)) S =
      mean v (fun U => surplus N (mask J U) S) := by
  unfold surplus
  rw [MixMean.sums]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm (mask J _ i),MixMean.scalar]
  exact mul_comm _ _

theorem best (N : ℕ) (J : ℝ) (u : ι → ℝ) (S : ι → Finset ℕ) :
    ∃ U : Menu N, mean u (fun x => surplus N (mask J U) (S x)) = J*excess N u S := by
  obtain ⟨U,hu,he⟩ := MixProfile.maximum N u S
  refine ⟨⟨U,mem_powerset.mpr hu⟩,?_⟩
  rw [linear,he,mul_sum]
  simp only [mask,ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hu]

def prices (N : ℕ) (J : ℝ) (S : ι → Finset ℕ) (d : ι → ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ i, w i ∈ Set.Icc (0:ℝ) J) ∧ (∀ i, i ∉ pairs N → w i = 0) ∧
    ∀ x, d x ≤ surplus N w (S x)

theorem exact_prices (N : ℕ) {J : ℝ} (hj : 0 ≤ J) (S : ι → Finset ℕ) (d : ι → ℝ) :
    prices N J S d ↔ ∀ u, distribution u → mean u d ≤ J * excess N u S := by
  constructor
  · rintro ⟨w,hw,_,hh⟩ u hu
    exact (MixMean.monotone hu hh).trans (dominated (w:=w) u S fun i _ => hw i)
  intro h
  have : Nonempty (Menu N) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩
  let F := fun x (U : Menu N) => surplus N (mask J U) (S x) - d x
  have hf (u : ι → ℝ) (hu : distribution u) : ∃ U, 0 ≤ mean u (fun x => F x U) := by
    obtain ⟨U,hU⟩ := best N J u S
    refine ⟨U,?_⟩
    unfold F
    rw [MixMean.sub,hU]
    exact sub_nonneg.mpr (h u hu)
  obtain ⟨v,hv,ht⟩ := game F 0 hf
  refine ⟨fun i => mean v (fun U => mask J U i),?_,?_,?_⟩
  · intro i
    exact ⟨MixMean.lower hv (fun U => by unfold mask; split <;> simp [hj]),
      MixMean.upper hv (fun U => by unfold mask; split <;> simp [hj])⟩
  · intro i hi
    have hz (U : Menu N) : mask J U i = 0 :=
      ite_eq_right (fun hm => hi ((mem_powerset.mp U.property) hm))
    simp [hz,mean]
  intro x
  have hx := ht x
  unfold F at hx
  rw [MixMean.sub,MixMean.constant hv] at hx
  rw [mixture]
  exact sub_nonneg.mp hx

theorem strict_failure (N : ℕ) {J : ℝ} (hj : 0 ≤ J) (S : ι → Finset ℕ) (d : ι → ℝ) :
    ¬ prices N J S d ↔ ∃ u, distribution u ∧ J * excess N u S < mean u d := by
  rw [exact_prices N hj S d]
  push Not
  rfl

end
end MixChoice

/-!
# The character tests may now cancel across the family
-/
namespace MixWitness
open Finset GlobalPairs LoadPairs GlobalRows GlobalCertificate SwapAveraging
  SparseSample MixMean MixProfile LoadWeights
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

theorem accounting {N : ℕ} (S : ι → Finset ℕ) {u : ι → ℝ} (hu : distribution u)
    (hs : ∀ x, S x ⊆ Ioo 1 N) {E B H : ℝ} (h : pooled N u S E)
    {w : Index N → ℝ} (hp : ∀ i, 0 ≤ w i) :
    w none * (mean u (fun x => gain N (S x)) - H) + cost w * (B-E) ≤
    mean u (fun x => (∑ j, w j * target N B H j) + ∑ n ∈ S x, dual w n) := by
  have hid (x : ι) :
      (∑ j, w j * target N B H j) + (∑ n ∈ S x, dual w n) =
      ∑ j, w j * (target N B H j - line (S x) (feature N j)) :=
    (sum_id (S x) w (feature N) (target N B H)).symm
  simp_rw [hid]
  rw [MixMean.sums,Fintype.sum_option]
  apply add_le_add
  · rw [MixMean.scalar,MixMean.sub,MixMean.constant hu]
    have hv (x : ι) : line (S x) (feature N none) = -gain N (S x) := composites (hs x)
    simp only [hv,target,mean,mul_neg,sum_neg_distrib]
    exact le_of_eq (by ring)
  rw [cost,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [MixMean.scalar,MixMean.sub,MixMean.constant hu]
  apply mul_le_mul_of_nonneg_left _ (hp _)
  change B-E ≤ B + line (original N) i.val - mean u (fun x => line (S x) i.val)
  linarith only [h i.val i.property]

theorem each {N : ℕ} {w : Index N → ℝ} (hp : ∀ j, 0 ≤ w j) {B H : ℝ}
    (hw : (∑ j, w j * target N B H j) + peak N (dual w) ≤ 0)
    {S : Finset ℕ} (hs : relaxed N S) :
    (∑ j, w j * target N B H j) + (∑ n ∈ S, dual w n) ≤
    surplus N (charge N (dual w)) S + cost w := by
  have hc : 0 ≤ cost w := sum_nonneg fun _ _ => hp _
  rw [signed]
  linarith only [hw,LoadPeak.bound hs (dual w),diagonal_le hs hc (prime_le hp)]

theorem pooled_bound {N : ℕ} {u : ι → ℝ} (hu : distribution u) {S : ι → Finset ℕ}
    (hs : ∀ x, relaxed N (S x)) {E B H : ℝ} (h : pooled N u S E)
    {w : Index N → ℝ} (hp : ∀ j, 0 ≤ w j)
    (hw : (∑ j, w j * target N B H j) + peak N (dual w) ≤ 0) :
    w none * (mean u (fun x => gain N (S x)) - H) +
      cost w * (B-E-1) ≤ mean u (fun x => surplus N (charge N (dual w)) (S x)) := by
  have hh := MixMean.monotone hu (fun x => each hp hw (hs x))
  rw [MixMean.add u (fun x => surplus N (charge N (dual w)) (S x)),MixMean.constant hu (cost w)] at hh
  linarith only [hh,accounting (B:=B) (H:=H) S hu (fun x => (hs x).1) h hp]

theorem obstruct {N : ℕ} {u : ι → ℝ} (hu : distribution u) {S : ι → Finset ℕ}
    (hs : ∀ x, relaxed N (S x)) {E B H : ℝ} (h : pooled N u S E)
    (hw : witness N (feature N) (target N B H))
    (hg : H < mean u (fun x => gain N (S x))) :
    B-E-1 ≤ excess N u S := by
  obtain ⟨w,hp,hn,hw⟩ := hw
  obtain ⟨hc,hpos⟩ := LoadWeights.positive hp hn
  have h₁ := pooled_bound hu hs h hp hw
  have h₂ := dominated (w:=charge N (dual w)) (J:=cost w) u S
    (fun i hi => ⟨LoadPairs.nonneg _ _ _,charge_le hp hc i hi⟩)
  by_contra! hx
  rcases eq_or_lt_of_le hc with he|ht
  · rw [← he] at hpos h₁ h₂
    have ht : 0 < w none := by linarith
    linarith only [h₁,h₂,mul_pos ht (sub_pos.mpr hg)]
  linarith only [h₁,h₂,mul_lt_mul_of_pos_left hx ht,mul_nonneg (hp none) (sub_nonneg.mpr hg.le)]

end
end MixWitness

/-!
# A finite rounding bound and an unconditional alternative for the original U4 problem
-/
namespace MixRepair
open Filter Finset Real GlobalPairs LoadPairs GlobalRows GlobalCertificate SwapAveraging
  SparseSample MixMean MixProfile MixWitness LoadAlternative GlobalBridge
  CharacterTransfer SemiprimeReduction TwistLevels PairedAsymptotic
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

theorem realize {N : ℕ} (hn : 4 ≤ N) (hl : 2 ≤ Real.log N)
    (hp : 2*(original N).card + 3 < N)
    {u : ι → ℝ} (hu : distribution u) {S : ι → Finset ℕ} (hs : ∀ x, relaxed N (S x))
    {E C : ℝ} (h : pooled N u S E)
    (hc : 4*(E + excess N u S + 2 + loss N) ≤ tolerance C N) :
    ∃ D A, Shape N D A ∧ Tests C N D A ∧
      mean u (fun x => gain N (S x)) - E - excess N u S - 3 - 2*loss N < D.card := by
  let H := mean u (fun x => gain N (S x)) - 1
  let B := E + excess N u S + 2
  have hw : ¬ witness N (feature N) (target N B H) := by
    intro hw
    have ht := obstruct hu hs h hw (by unfold H; linarith)
    unfold B at ht
    linarith
  have hh := mt (GlobalCertificate.complete hn (feature N) (target N B H)) hw
  push Not at hh
  obtain ⟨a,b,hm,ha⟩ := hh
  obtain ⟨D,A,hD,hA,hg⟩ := realize_swap (B:=B) (H:=H) hn hl hp hc hm ha
  refine ⟨D,A,hD,hA,?_⟩
  unfold B H at hg
  linarith only [hg]

def stable (N c : ℕ) (H : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] (u : α → ℝ), distribution u →
    ∀ S : α → Finset ℕ, (∀ x, relaxed N (S x)) → pooled N u S (err N c) →
      excess N u S ≤ err N c → mean u (fun x => gain N (S x)) ≤ H

theorem stability {N c : ℕ} {H : ℝ} (he : 1 < err N c)
    (hw : witness N (feature N) (target N (3*err N c) H)) :
    stable N c H := by
  intro α _ u hu S hs h hx
  by_contra! hh
  linarith only [obstruct hu hs h hw hh,he,hx]

theorem alternative (c : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, stable N c ((B+1)*scale N) ∨ large N (c+11) B := by
  filter_upwards [separator_or_swap c B,grow.eventually (eventually_ge_atTop 1),
    PrimeLayer.roots.eventually (eventually_gt_atTop 1)] with N h hl hr
  have he : 1 < err N c :=
    hr.trans_le (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hl))
  exact h.imp_left (stability he)

def Claim : Prop :=
  ∀ c : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N → stable N c (B*scale N)

theorem required (h : Published) : Claim := by
  intro c
  obtain ⟨B,hB,hu⟩ := LoadAlternative.upper h (c+11)
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [alternative c B,hu] with N ha hb
  exact fun he => ha.resolve_right (hb he)

theorem use_one {N c : ℕ} {H C : ℝ} (hh : stable N c H) (hl : 1 ≤ L N) (hj : C ≤ c)
    {D A : Finset ℕ} (hs : Shape N D A) (ht : Tests C N D A) : (D.card:ℝ) ≤ H := by
  obtain ⟨S,hS,rfl,rfl,he⟩ := GlobalChanges.recover hs
  have hr : relaxed N S := ⟨hS.1,fun i hi j hj h => (hS.2 i hi j hj h).elim⟩
  have ht' := EdgeCount.upgrade hl hj ht
  have hm := of_test he ht' (by unfold tolerance; positivity)
  rw [tolerance,Real.rpow_natCast] at hm
  have hp : pooled N (fun _ : Unit => 1) (fun _ => S) (err N c) := by
    intro f hf
    simpa [mean,line,err,root,L] using hm f hf
  have hx : excess N (fun _ : Unit => 1) (fun _ => S) ≤ err N c := by
    have hz : excess N (fun _ : Unit => 1) (fun _ => S) = 0 := by
      refine sum_eq_zero fun i _ => max_eq_left ?_
      simpa [net,mean] using MixProfile.safe hS i
    rw [hz]
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith : 0 ≤ L N) _)
  have hy := hh (fun _ : Unit => 1) (by simp [distribution]) (fun _ => S) (fun _ => hr) hp hx
  rw [GlobalChanges.balance he]
  simpa [mean,gain] using hy

theorem sufficient (h : Claim) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C _
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨B,hB,hh⟩ := h c
  refine ⟨B,hB,?_⟩
  filter_upwards [hh,grow.eventually (eventually_ge_atTop 1)] with N ht hl
  intro he D A hs hT
  exact (Nat.cast_le.mpr (card_le_card (show Restorable.free N D A ⊆ D from sdiff_subset))).trans
    (use_one (ht he) hl hc.le hs hT)

theorem exact_mixtures : SemiprimeReduction.Published ↔ Claim := ⟨required,sufficient⟩

end
end MixRepair

/-!
# Clipping the averaged occupancy of every complementary pair
-/
namespace MixSlots
open Finset GlobalPairs LoadPairs GlobalRows SparseSample MixMean MixProfile EdgeBlend GlobalRound
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def occ (u : ι → ℝ) (S : ι → Finset ℕ) (n : ℕ) := mean u fun x => flag (S x) n

def spill (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (i : ℕ) :=
  max 0 (occ u S i + occ u S (N-i) - 1)

def overflow (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) :=
  ∑ i ∈ slots N, spill N u S i

def left (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (i : ℕ) :=
  occ u S i - spill N u S i

theorem bounded {u : ι → ℝ} (hu : distribution u) (S : ι → Finset ℕ) (i : ℕ) :
    occ u S i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact MixMean.lower hu fun x => by unfold flag; split <;> norm_num
  exact MixMean.upper hu fun x => by unfold flag; split <;> norm_num

theorem choice (N : ℕ) {u : ι → ℝ} (hu : distribution u) (S : ι → Finset ℕ) :
    mix (left N u S) (fun i => occ u S (N-i)) := by
  intro i
  obtain ⟨ha,_⟩ := bounded hu S i
  obtain ⟨hb,hb'⟩ := bounded hu S (N-i)
  unfold left spill
  exact ⟨sub_nonneg.mpr (max_le ha (by linarith)),hb,by
    linarith only [le_max_right (0:ℝ) (occ u S i + occ u S (N-i) - 1)]⟩

theorem positive (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) : 0 ≤ overflow N u S :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem identity {N i : ℕ} {u : ι → ℝ} (hu : distribution u) (S : ι → Finset ℕ)
    (hi : i ∈ pairs N) : net N u S i = occ u S i + occ u S (N-i) - 1 := by
  unfold net
  simp_rw [endpoints hi]
  rw [MixMean.sub,MixMean.constant hu,MixMean.add]
  rfl

theorem restricted {N : ℕ} {u : ι → ℝ} (hu : distribution u)
    {S : ι → Finset ℕ} (hs : ∀ x, relaxed N (S x)) :
    overflow N u S = excess N u S := by
  have he : excess N u S = ∑ i ∈ pairs N, spill N u S i :=
    sum_congr rfl fun i hi => by rw [spill,← identity hu S hi]
  rw [he]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro i hi hn
  have h (x : ι) : flag (S x) i + flag (S x) (N-i) ≤ 1 := by
    have he : i ∈ S x → N-i ∉ S x := by
      intro h₁ h₂
      have := slot hi
      exact hn (mem_filter.mpr ⟨hi,(hs x).2 i h₁ (N-i) h₂ (by omega)⟩)
    unfold flag
    split_ifs <;> norm_num
    grind
  have ha := MixMean.upper hu h
  rw [MixMean.add] at ha
  exact max_eq_left (sub_nonpos.mpr ha)

theorem diag {N : ℕ} (S : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    -1 ≤ ∑ n ∈ diagonal N S, f n := by
  have hd : diagonal N S ⊆ {N/2} := by
    intro n h
    have := (mem_filter.mp h).2
    exact mem_singleton.mpr (by omega)
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i (_ : i ∈ diagonal N S) => hf i)
  have h₁ := (card_le_card hd).trans (card_singleton _).le
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact (abs_le.mp (h.trans (by exact_mod_cast h₁))).1

theorem point_mean (u : ι → ℝ) (S : ι → Finset ℕ) (f : ℕ → ℝ) (i : ℕ) :
    mean u (fun x => point (S x) f i) = occ u S i * f i := by
  simp only [occ,mean,flag,point,sum_mul,mul_assoc,ite_mul,one_mul,zero_mul]

theorem estimate {N : ℕ} {u : ι → ℝ} (hu : distribution u)
    {S : ι → Finset ℕ} (hs : ∀ x, S x ⊆ Ioo 1 N)
    {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    value N (left N u S) (fun i => occ u S (N-i)) f -
      mean u (fun x => line (S x) f) ≤ overflow N u S + 1 := by
  have h (i : ℕ) (_ : i ∈ slots N) :
      left N u S i * low f i + occ u S (N-i) * high N f i ≤
        mean u (fun x => point (S x) f i + point (S x) f (N-i)) + spill N u S i := by
    rw [MixMean.add,point_mean,point_mean]
    have he : occ u S i * low f i = occ u S i * f i := by
      by_cases hi : 1 < i
      · rw [low,ite_eq_left hi]
      have hz (x : ι) : flag (S x) i = 0 :=
        ite_eq_right (fun hh => hi (mem_Ioo.mp (hs x hh)).1)
      simp [occ,hz,mean]
    have hh : -1 ≤ low f i := by
      unfold low
      split
      · exact (abs_le.mp (hf i)).1
      norm_num
    rw [left,sub_mul,he,high]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ spill N u S i from le_max_left _ _)]
  have hu' := sum_le_sum h
  rw [sum_add_distrib (g:=spill N u S),← MixMean.sums u (slots N)
    (fun x i => point (S x) f i + point (S x) f (N-i))] at hu'
  have hd := MixMean.lower hu fun x => diag (N:=N) (S x) hf
  unfold line
  simp_rw [fun x => split_slots (hs x) f]
  rw [MixMean.add,value,overflow]
  linarith only [hu',hd]

end
end MixSlots

/-!
# Simultaneous rounding through level N, even when the input sets have arbitrary conflicts
-/
namespace MixRound
open Finset Filter Real GlobalPairs GlobalRows GlobalChanges SparseSample MixMean MixProfile
  MixSlots GlobalRound GlobalBridge GlobalRepair SwapAveraging RoundTests TwistLevels
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def drift (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (f : ℕ → ℝ) :=
  mean u (fun x => line (S x) f) - line (original N) f

def fee (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) := loss N + overflow N u S + 1

def follows (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (T : Finset ℕ) (H : ℝ) : Prop :=
  ∀ f ∈ insert bad (rows N), line T f - mean u (fun x => line (S x) f) ≤ H

theorem count {N : ℕ} (hn : 4 ≤ N) :
    ((insert bad (rows N)).card:ℝ) ≤ 8*(N:ℝ)^2 := by
  have h (f : ℕ → ℂ) (_ : f ∈ family N) : (signs f).card ≤ 4 := by
    unfold signs
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_insert_le _ _).trans (by simp)
  have h₁ : (rows N).card ≤ (N*N+1)*4 := by
    refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
    simpa using Nat.mul_le_mul_right 4 (RoundTests.count N)
  have ht := (card_insert_le bad (rows N)).trans (Nat.add_le_add_right h₁ 1)
  have h₂ : ((insert bad (rows N)).card:ℝ) ≤ ((N:ℝ)*N+1)*4+1 := by exact_mod_cast ht
  have : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  nlinarith

theorem row_le {N : ℕ} (f : ℕ → ℝ) (hf : f ∈ insert bad (rows N)) (i : ℕ) :
    |f i| ≤ 1 := by
  rcases mem_insert.mp hf with rfl|hf
  · exact bad_le i
  exact rows_bounded N f hf i

theorem subset {N M : ℕ} (h : M ≤ N) : rows M ⊆ rows N := by
  intro f hf
  obtain ⟨g,hg,hf⟩ := mem_biUnion.mp hf
  refine mem_biUnion.mpr ⟨g,?_,hf⟩
  rcases mem_insert.mp hg with rfl|hg
  · exact mem_insert_self _ _
  obtain ⟨q,hq,hg⟩ := mem_biUnion.mp hg
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨q,Icc_subset_Icc le_rfl h hq,hg⟩)

theorem near {N : ℕ} (hn : 4 ≤ N) (hl : 2 ≤ L N)
    {u : ι → ℝ} (hu : distribution u) {S : ι → Finset ℕ} (hs : ∀ x, S x ⊆ Ioo 1 N) :
    ∃ T, admissible N T ∧ follows N u S T (fee N u S) := by
  obtain ⟨T,hT,ht⟩ := jointly hn hl _ row_le (count hn) (choice N hu S)
  refine ⟨T,hT,fun f hf => ?_⟩
  unfold fee loss line
  have hh := estimate hu hs (row_le f hf)
  unfold line at hh
  linarith only [ht f hf,hh]

theorem small_of_follows {N : ℕ} {u : ι → ℝ} {S : ι → Finset ℕ} {T : Finset ℕ}
    {E H : ℝ} (ht : follows N u S T H) (h : pooled N u S E) :
    small N T (E+H) := by
  intro f hf
  have hq : Q N ≤ N := by
    unfold Q
    refine Nat.floor_le_of_le ?_
    have h₁ : (N:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) N
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,h₁⟩
  change line T f - line (original N) f ≤ _
  linarith only [ht f (mem_insert_of_mem (subset hq hf)),h f hf]

theorem repair {N : ℕ} (hn : 4 ≤ N) (hl : 2 ≤ L N) (hp : 2*(original N).card + 3 < N)
    {u : ι → ℝ} (hu : distribution u) {S : ι → Finset ℕ} (hs : ∀ x, S x ⊆ Ioo 1 N)
    {E : ℝ} (h : pooled N u S E) :
    ∃ T, admissible N T ∧ T.card = (original N).card ∧
      follows N u S T (E+2*fee N u S) := by
  obtain ⟨U,hU,hf⟩ := near hn hl hu hs
  obtain ⟨T,hT,he,hsub⟩ := fixsize hU hp
  refine ⟨T,hT,he,fun f hi => ?_⟩
  have hh := change_le hsub (row_le f hi)
  rw [he] at hh
  change line T f - line U f ≤ _ at hh
  linarith only [hf f hi,hh,GlobalRows.size_le (small_of_follows hf h)]

theorem gain_le {N : ℕ} {u : ι → ℝ} {S : ι → Finset ℕ} (hs : ∀ x, S x ⊆ Ioo 1 N)
    {T : Finset ℕ} (ht : admissible N T) (he : T.card = (original N).card)
    {H : ℝ} (h : follows N u S T H) :
    mean u (fun x => gain N (S x)) ≤ ((original N \ T).card:ℝ) + H := by
  have hh := h bad (mem_insert_self _ _)
  have hv (x : ι) : line (S x) bad = -gain N (S x) := LoadWeights.composites (hs x)
  have ht' : line T bad = -gain N T := bad_sum ht
  simp only [hv,ht',mean,mul_neg,sum_neg_distrib] at hh
  rw [balance he]
  change mean u (fun x => gain N (S x)) ≤ gain N T + H
  unfold mean
  linarith only [hh]

end
end MixRound

/-!
# No individual requirements on cardinalities, tests or complementary pairs
-/
namespace MixExact
open Finset Filter Real GlobalPairs GlobalRows GlobalChanges SparseSample MixMean MixProfile
  MixSlots GlobalBridge GlobalRepair SwapAveraging TwistLevels MixRound
  CharacterTransfer SemiprimeReduction PairedAsymptotic LoadAlternative
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def compatible (N c : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) : Prop :=
  distribution u ∧ (∀ x, S x ⊆ Ioo 1 N) ∧ pooled N u S (err N c) ∧ overflow N u S ≤ err N c

theorem step {N : ℕ} (hl : 64 ≤ L N) (c : ℕ) : 64*err N c ≤ err N (c+1) := by
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hp : 0 ≤ L N := by linarith
  unfold err
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ root N * L N^c by positivity)]

theorem make {N c : ℕ} (hn : 4 ≤ N) (hl : 64 ≤ L N) (hp : 2*(original N).card + 3 < N)
    {u : ι → ℝ} {S : ι → Finset ℕ} (h : compatible N c u S) :
    ∃ T, Shape N (original N \ T) (T \ original N) ∧
      Tests ((c+3:ℕ):ℝ) N (original N \ T) (T \ original N) ∧
      mean u (fun x => gain N (S x)) ≤ ((original N \ T).card:ℝ) + err N (c+2) ∧
      ∀ f ∈ RoundTests.rows N, line T f - line (original N) f ≤ drift N u S f + err N (c+2) := by
  obtain ⟨hu,hs,ht,ho⟩ := h
  obtain ⟨T,hT,he,hf⟩ := repair hn (by linarith) hp hu hs ht
  have hL : 1 ≤ L N := by linarith
  have hroot : 1 ≤ root N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hx : 1 ≤ err N c := one_le_mul_of_one_le_of_one_le hroot (one_le_pow₀ hL)
  have hy : err N c ≤ err N (c+1) := mono_err hL (by omega)
  have hz : loss N ≤ 18 * err N (c+1) := by
    have h₁ : err N 1 ≤ err N (c+1) := mono_err hL (by omega)
    rw [show loss N = 18 * err N 1 by unfold loss err L root; rw [pow_one,mul_assoc]]
    exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  have hcost : err N c + 2*fee N u S ≤ err N (c+2) := by
    unfold fee
    linarith only [step hl (c+1),hx,hy,hz,ho]
  have hg : follows N u S T (err N (c+2)) := fun f hi => (hf f hi).trans hcost
  refine ⟨T,get_shape hT he,test_le (small_of_follows hg ht) ?_,gain_le hs hT he hg,?_⟩
  · rw [tolerance,Real.rpow_natCast]
    change 2*(err N c + err N (c+2)) ≤ err N (c+3)
    linarith only [step hl (c+2),hx,mono_err (a:=c) (b:=c+2) hL (by omega)]
  intro f hi
  unfold drift
  linarith only [hg f (mem_insert_of_mem hi)]

def robust (N c : ℕ) (H : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] (u : α → ℝ) (S : α → Finset ℕ),
    compatible N c u S → mean u (fun x => gain N (S x)) ≤ H

theorem alternative (c : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, robust N c (B*scale N + err N (c+2)) ∨ large N (c+3) B := by
  filter_upwards [eventually_ge_atTop 4,grow.eventually (eventually_ge_atTop 64),
    GlobalRepair.enough] with N hn hl hp
  by_cases hh : large N (c+3) B
  · exact Or.inr hh
  left
  intro α _ u S h
  obtain ⟨T,hs,ht,hg,_⟩ := make hn hl hp h
  have hx : ((original N \ T).card:ℝ) ≤ B*scale N :=
    le_of_not_gt fun h' => hh ⟨_,_,hs,ht,h'⟩
  exact hg.trans (by linarith)

def Claim : Prop := ∀ c : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
  Even N → robust N c (B*scale N)

theorem required (h : Published) : Claim := by
  intro c
  obtain ⟨B,hB,hu⟩ := LoadAlternative.upper h (c+3)
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [alternative c B,hu,RateUniform.parameter (c+2)] with N ha hb hh
  intro he α _ u S ht
  have hg := ha.resolve_right (hb he) u S ht
  linarith only [hg,hh.2.2.1,hh.2.1]

theorem sufficient (h : Claim) : Published := by
  apply MixRepair.sufficient
  intro c
  obtain ⟨B,hB,hu⟩ := h c
  refine ⟨B,hB,?_⟩
  filter_upwards [hu] with N hv
  intro he α _ u hu S hs ht hx
  exact hv he u S ⟨hu,fun i => (hs i).1,ht,(restricted hu hs).trans_le hx⟩

theorem exact_average : SemiprimeReduction.Published ↔ Claim := ⟨required,sufficient⟩

end
end MixExact

/-!
# A common integer price vector with a cap that depends on the number of pairs
-/
namespace MixRates
open Filter Finset Real GlobalRows GlobalPairs GlobalChanges SparseSample MixMean MixProfile
  LoadPairs MixChoice MixSlots TwistLevels CharacterTransfer SemiprimeReduction
  SwapAveraging PairedAsymptotic LoadAlternative
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def cap (N c : ℕ) := ⌈(2*((pairs N).card:ℝ)+1) / err N c⌉₊

def table (N c : ℕ) (S : ι → Finset ℕ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ i, w i ≤ cap N c) ∧ (∀ i, i ∉ pairs N → w i = 0) ∧
    ∀ x, ((pairs N).card:ℝ)+1 ≤ surplus N (fun i => w i) (S x)

omit [Fintype ι] in
theorem integer {N c : ℕ} (he : 0 < err N c) {S : ι → Finset ℕ}
    (h : prices N 1 S (fun _ => err N c)) : table N c S := by
  obtain ⟨w,hw,ho,hs⟩ := h
  let m := cap N c
  let v := fun i => ⌈(m:ℝ)*w i⌉₊
  have hv (i : ℕ) : v i ≤ m :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) (hw i).2)
  have hz (i : ℕ) (hi : i ∉ pairs N) : v i = 0 := by simp [v,ho i hi]
  refine ⟨v,hv,hz,fun x => ?_⟩
  have hb (i : ℕ) (_ : i ∈ pairs N) :
      (m:ℝ)*(w i * bias N (S x) i) ≤ (v i:ℝ)*bias N (S x) i + 1 := by
    have hl : (m:ℝ)*w i ≤ v i := Nat.le_ceil _
    have hh : (v i:ℝ) < (m:ℝ)*w i + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hw i).1)
    unfold bias
    split_ifs <;> linarith
  have hh := sum_le_sum hb
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  have hm : 2*((pairs N).card:ℝ)+1 ≤ (m:ℝ)*err N c := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have ht := mul_le_mul_of_nonneg_left (hs x) (Nat.cast_nonneg (α:=ℝ) m)
  unfold surplus at ht ⊢
  linarith only [hh,hm,ht]

theorem collect {N c : ℕ} {H : ℝ} (h : MixExact.robust N c H)
    {S : ι → Finset ℕ} (hs : ∀ x, relaxed N (S x))
    (ht : ∀ x, small N (S x) (err N c)) (hg : ∀ x, H < gain N (S x)) :
    prices N 1 S (fun _ => err N c) := by
  rw [exact_prices N zero_le_one]
  intro u hu
  rw [MixMean.constant hu,one_mul]
  by_contra! hx
  have hm : pooled N u S (err N c) := by
    intro f hf
    rw [sub_le_iff_le_add]
    exact MixMean.upper hu fun x => sub_le_iff_le_add.mp (ht x f hf)
  have hh := h u S ⟨hu,fun x => (hs x).1,hm,(restricted hu hs).trans_le hx.le⟩
  obtain ⟨i,hi⟩ : ∃ i, 0 < u i := by
    by_contra! hn
    have ha := sum_nonpos (s:=univ) fun i _ => hn i
    linarith only [ha,hu.2]
  have hv : mean u (fun _ => H) < mean u (fun x => gain N (S x)) :=
    sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hg x).le (hu.1 x))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hg i) hi⟩
  rw [MixMean.constant hu] at hv
  exact hv.not_ge hh

def casesAt (N c : ℕ) (H : ℝ) :=
  (Ioo 1 N).powerset.filter fun S => relaxed N S ∧ small N S (err N c) ∧ H < gain N S

def certified (N c : ℕ) (H : ℝ) := table N c (fun x : ↥(casesAt N c H) => x.val)

theorem obtain_table {N c : ℕ} {H : ℝ} (he : 0 < err N c) (h : MixExact.robust N c H) :
    certified N c H :=
  integer he (collect h (fun x => (mem_filter.mp x.property).2.1)
    (fun x => (mem_filter.mp x.property).2.2.1) (fun x => (mem_filter.mp x.property).2.2.2))

theorem apply_table {N c : ℕ} {H C : ℝ} (h : certified N c H)
    (hl : 1 ≤ L N) (hj : C ≤ c)
    {D A : Finset ℕ} (hs : Shape N D A) (ht : Tests C N D A) : (D.card:ℝ) ≤ H := by
  obtain ⟨S,hS,rfl,rfl,he⟩ := GlobalChanges.recover hs
  have hr : relaxed N S := ⟨hS.1,fun i hi j hj h => (hS.2 i hi j hj h).elim⟩
  have ht' := EdgeCount.upgrade hl hj ht
  have hm := of_test he ht' (by unfold tolerance; positivity)
  rw [tolerance,Real.rpow_natCast] at hm
  rw [balance he]
  by_contra! hh
  have hx : S ∈ casesAt N c H :=
    mem_filter.mpr ⟨mem_powerset.mpr hS.1,hr,hm,hh⟩
  obtain ⟨w,_,_,hw⟩ := h
  have hy : surplus N (fun i => w i) S ≤ 0 := sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (MixProfile.safe hS i)
  exact (by positivity : (0:ℝ) < (pairs N).card+1).not_ge ((hw ⟨S,hx⟩).trans hy)

theorem alternative (c : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, certified N c (B*scale N + err N (c+2)) ∨ large N (c+3) B := by
  filter_upwards [MixExact.alternative c B,grow.eventually (eventually_gt_atTop 0),
    PrimeLayer.roots.eventually (eventually_gt_atTop 0)] with N ha hl hr
  exact ha.imp_left (obtain_table (by unfold err; positivity))

def Claim : Prop := ∀ c : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
  Even N → certified N c (B*scale N)

theorem exact_cap : SemiprimeReduction.Published ↔ Claim := by
  constructor
  · intro h c
    obtain ⟨B,hB,hu⟩ := MixExact.required h c
    refine ⟨B,hB,?_⟩
    filter_upwards [hu,grow.eventually (eventually_gt_atTop 0),
      PrimeLayer.roots.eventually (eventually_gt_atTop 0)] with N hh hl hr
    exact fun he => obtain_table (by unfold err; positivity) (hh he)
  intro h
  apply ExplicitCertificates.exact_free.mpr
  intro C _
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨B,hB,hh⟩ := h c
  refine ⟨B,hB,?_⟩
  filter_upwards [hh,grow.eventually (eventually_ge_atTop 1)] with N ht hl
  intro he D A hs hT
  exact (Nat.cast_le.mpr (card_le_card (show Restorable.free N D A ⊆ D from sdiff_subset))).trans
    (apply_table (ht he) hl hc.le hs hT)

end
end MixRates
