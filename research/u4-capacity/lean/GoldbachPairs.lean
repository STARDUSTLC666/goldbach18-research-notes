import GoldbachSparse

/-!
# Common prime pairs and the equivalent sparse-pair problem

RateUniform.many gives explicit weights on large collections without a restriction on sums.
RateExact.exact_sparse_pairs is an equivalence. Uniform existence on the remaining targets is open.
-/

/-!
# Counting complementary slots, with the diagonal treated separately
-/
namespace LoadPairs
open Finset GlobalPairs SwapAveraging
open scoped Classical
noncomputable section

def pairs (N : ℕ) := (slots N).filter fun i => i.Prime ∧ (N-i).Prime
def absent (N : ℕ) (S : Finset ℕ) := (pairs N).filter fun i => i ∉ S ∧ N-i ∉ S
def twice (N : ℕ) (S : Finset ℕ) := (pairs N).filter fun i => i ∈ S ∧ N-i ∈ S
def single (N : ℕ) (S : Finset ℕ) := (pairs N).filter fun i => i ∈ S ∨ N-i ∈ S

def relaxed (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Ioo 1 N ∧ ∀ x ∈ S, ∀ y ∈ S, x+y = N → x.Prime ∧ y.Prime

def point (S : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) := if i ∈ S then f i else 0
def diagonal (N : ℕ) (S : Finset ℕ) := S.filter fun i => 2*i=N

theorem split_slots {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioo 1 N) (f : ℕ → ℝ) :
    ∑ n ∈ S, f n = (∑ i ∈ slots N, (point S f i + point S f (N-i))) +
      ∑ n ∈ diagonal N S, f n := by
  have h₁ : (∑ i ∈ slots N, point S f i) = ∑ n ∈ S.filter (fun n => 2*n<N), f n := by
    have he : slots N ∩ S = S.filter (fun n => 2*n<N) := by
      ext n
      rw [mem_inter,mem_filter]
      refine ⟨fun h => ⟨h.2,(slot h.1).2⟩,fun h => ⟨?_,h.1⟩⟩
      have := mem_Ioo.mp (hs h.1)
      exact mem_filter.mpr ⟨mem_range.mpr this.2,by omega⟩
    simp only [point,sum_ite_mem,he]
  have h₂ : (∑ i ∈ slots N, point S f (N-i)) = ∑ n ∈ S.filter (fun n => N<2*n), f n := by
    unfold point
    rw [← sum_filter]
    refine sum_bij (fun i _ => N-i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      obtain ⟨hm,h⟩ := mem_filter.mp hi
      have := slot hm
      exact mem_filter.mpr ⟨h,by omega⟩
    · intro i hi j hj he
      have := slot (mem_filter.mp hi).1
      have := slot (mem_filter.mp hj).1
      omega
    intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    have := mem_Ioo.mp (hs h)
    have he : N-(N-j)=j := by omega
    exact ⟨N-j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by rwa [he]⟩,he⟩
  rw [sum_add_distrib,h₁,h₂,diagonal,sum_filter,sum_filter,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | simp

def charge (N : ℕ) (f : ℕ → ℝ) (i : ℕ) := max 0 (min (f i) (f (N-i)))

theorem nonneg (N : ℕ) (f : ℕ → ℝ) (i : ℕ) : 0 ≤ charge N f i := le_max_left _ _

theorem diagonal_le {N : ℕ} {S : Finset ℕ} (hs : relaxed N S) {f : ℕ → ℝ}
    {J : ℝ} (hj : 0 ≤ J) (hf : ∀ p : ℕ, p.Prime → f p ≤ J) :
    ∑ n ∈ diagonal N S, f n ≤ J := by
  have hd : diagonal N S ⊆ {N/2} := by
    intro n h
    have := (mem_filter.mp h).2
    exact mem_singleton.mpr (by omega)
  have hu (n : ℕ) (h : n ∈ diagonal N S) : f n ≤ J := by
    obtain ⟨hm,he⟩ := mem_filter.mp h
    exact hf n (hs.2 n hm n hm (by omega)).1
  refine (sum_le_sum hu).trans ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => hj)).trans ?_)
  simp

end
end LoadPairs

/-!
# How much each missing prime pair costs in the dual inequality
-/
namespace LoadPeak
open Finset GlobalPairs LoadPairs
open scoped Classical
noncomputable section

theorem slot_bound {N : ℕ} {S : Finset ℕ} (hs : relaxed N S)
    (f : ℕ → ℝ) {i : ℕ} (hi : i ∈ slots N) :
    (point S f i + point S f (N-i)) + (if i ∈ absent N S then charge N f i else 0) ≤
      max 0 (max (low f i) (high N f i)) + (if i ∈ twice N S then charge N f i else 0) := by
  have h₁ : i ∈ S → 1 < i := fun h => (mem_Ioo.mp (hs.1 h)).1
  have h₂ : i ∈ pairs N → 1 < i := fun h => (mem_filter.mp h).2.1.one_lt
  have h₃ (h : i ∈ S) (h' : N-i ∈ S) : i ∈ pairs N := by
    have := slot hi
    exact mem_filter.mpr ⟨hi,hs.2 i h _ h' (by omega)⟩
  by_cases h : i ∈ S
  · by_cases h' : N-i ∈ S
    · simp only [point,h,h',ite_true,absent,twice,mem_filter,h₃ h h',not_true_eq_false,
        and_true,and_false,ite_false,add_zero,low,high,h₁ h,charge]
      grind
    simp [point,absent,twice,h,h',low,high,h₁ h]
  by_cases h' : N-i ∈ S
  · simp [point,absent,twice,h,h',high]
  by_cases hp : i ∈ pairs N
  · simp only [point,absent,twice,mem_filter,h,h',hp,not_false_eq_true,
      and_true,and_false,ite_true,ite_false,zero_add,add_zero,low,high,h₂ hp,charge]
    grind
  simp [point,absent,twice,h,h',hp]

theorem bound {N : ℕ} {S : Finset ℕ} (hs : relaxed N S) (f : ℕ → ℝ) :
    (∑ n ∈ S, f n) + (∑ i ∈ absent N S, charge N f i) ≤
      peak N f + (∑ i ∈ twice N S, charge N f i) + (∑ n ∈ diagonal N S, f n) := by
  have h₁ : slots N ∩ absent N S = absent N S :=
    inter_eq_right.mpr ((filter_subset _ _).trans (filter_subset _ _))
  have h₂ : slots N ∩ twice N S = twice N S :=
    inter_eq_right.mpr ((filter_subset _ _).trans (filter_subset _ _))
  have h := sum_le_sum (s:=slots N) (fun i hi => slot_bound hs f hi)
  rw [sum_add_distrib,sum_ite_mem,h₁,sum_add_distrib (f:=fun i =>
    max 0 (max (low f i) (high N f i))),sum_ite_mem,h₂] at h
  rw [split_slots hs.1,peak,add_right_comm]
  exact add_le_add_left h _

theorem constrained {N : ℕ} {S : Finset ℕ} (hs : admissible N S) (f : ℕ → ℝ) :
    (∑ n ∈ S, f n) + (∑ i ∈ absent N S, charge N f i) ≤ peak N f := by
  have ht : twice N S = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro i hi
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hi
    have := slot (mem_filter.mp hm).1
    exact hs.2 i ha _ hb (by omega)
  have hd : diagonal N S = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact hs.2 i hm i hm (by omega)
  have hh : relaxed N S := ⟨hs.1,fun i hi j hj he => (hs.2 i hi j hj he).elim⟩
  simpa only [ht,hd,sum_empty,add_zero] using bound hh f

theorem relaxed_bound {N : ℕ} {S : Finset ℕ} (hs : relaxed N S) {f : ℕ → ℝ}
    {J : ℝ} (hj : 0 ≤ J) (hf : ∀ p : ℕ, p.Prime → f p ≤ J) :
    ∑ n ∈ S, f n ≤ peak N f + (∑ i ∈ pairs N, charge N f i) + J := by
  have ha : 0 ≤ ∑ i ∈ absent N S, charge N f i := sum_nonneg (fun i _ => nonneg _ _ i)
  have ht : (∑ i ∈ twice N S, charge N f i) ≤ ∑ i ∈ pairs N, charge N f i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => nonneg _ _ i)
  linarith only [ha,ht,bound hs f,diagonal_le hs hj hf]

end
end LoadPeak

/-!
# A comparison set, allowed to retain prime-prime pairs but no other sums
-/
namespace LoadTrial
open Finset Real RoundTests RoundRepair ResidueSwap SwapAveraging CharacterTransfer
  GlobalRows SemiprimeReduction LoadPairs
open scoped Classical
noncomputable section

def trial (N : ℕ) (E M : ℝ) : Prop :=
  ∃ S, relaxed N S ∧ small N S E ∧ M ≤ ((S \ original N).card:ℝ)

theorem convert {N : ℕ} {U V : Finset ℕ} (hu : U ⊆ original N)
    (hv : ∀ a ∈ V, safe N a) (he : U.card = V.card)
    {C : ℝ} (hc : 0 ≤ tolerance C N) (ht : Tests C N U V) :
    trial N (tolerance C N) V.card := by
  let S := (original N \ U) ∪ V
  have ha {i : ℕ} (h : i ∈ V) : i ∉ original N :=
    fun hh => (hv i h).2.2.1 (mem_filter.mp hh).2
  have h₁ : original N \ S = U := by
    ext i
    simp only [S,mem_sdiff,mem_union]
    exact ⟨fun h => Classical.byContradiction fun hh => h.2 (Or.inl ⟨h.1,hh⟩),
      fun h => ⟨hu h,fun hh => hh.elim (fun ht => ht.2 h) (fun ht => ha ht (hu h))⟩⟩
  have h₂ : S \ original N = V := by
    ext i
    simp only [S,mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hh => h.2 hh.1),fun h => ⟨Or.inr h,ha h⟩⟩
  have h₃ : S.card = (original N).card := by
    have a := card_sdiff_add_card_inter (original N) S
    have b := card_sdiff_add_card_inter S (original N)
    rw [inter_comm,h₁,he] at a
    rw [h₂] at b
    exact b.symm.trans a
  refine ⟨S,⟨?_,?_⟩,of_test h₃ (by rwa [h₁,h₂]) hc,by rw [h₂]⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1
    obtain ⟨h₄,h₅,_⟩ := hv i h
    exact mem_Ioo.mpr ⟨h₄,by omega⟩
  intro x hx y hy hxy
  rcases mem_union.mp hx with hp|hp <;> rcases mem_union.mp hy with hq|hq
  · exact ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2,(mem_filter.mp (mem_sdiff.mp hq).1).2⟩
  · have h := (hv y hq).2.2.2
    rw [show N-y=x by omega] at h
    exact (h (mem_filter.mp (mem_sdiff.mp hp).1).2).elim
  · have h := (hv x hp).2.2.2
    rw [show N-x=y by omega] at h
    exact (h (mem_filter.mp (mem_sdiff.mp hq).1).2).elim
  have := (hv x hp).2.1
  have := (hv y hq).2.1
  omega

theorem trim_both {N : ℕ} {U V : Finset ℕ} {M E : ℝ} (hu : U ⊆ original N)
    (hv : ∀ a ∈ V, safe N a) (hm : 6*E ≤ M)
    (h₁ : |(U.card:ℝ)-M| ≤ 3*E) (h₂ : |(V.card:ℝ)-M| ≤ E)
    (ht : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
      ‖test χ V - test χ U‖ ≤ 3*E) :
    ∃ D A, D ⊆ original N ∧ (∀ a ∈ A, safe N a) ∧ D.card = A.card ∧ M/2 ≤ (A.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A - test χ D‖ ≤ 21*E := by
  obtain ⟨hl,hb⟩ := abs_le.mp h₁
  obtain ⟨hh,ha⟩ := abs_le.mp h₂
  let k := min U.card V.card
  have hlk : M-3*E ≤ (k:ℝ) := by
    unfold k
    rw [Nat.cast_min]
    exact le_min (by linarith) (by linarith)
  obtain ⟨D,hD,heD⟩ := exists_subset_card_eq (show k ≤ U.card from min_le_left _ _)
  obtain ⟨A,hA,heA⟩ := exists_subset_card_eq (show k ≤ V.card from min_le_right _ _)
  refine ⟨D,A,hD.trans hu,fun a h => hv a (hA h),heD.trans heA.symm,by rw [heA]; linarith,?_⟩
  intro q _ χ hq
  have hV := diff χ hA
  have hD' := diff χ hD
  rw [heA] at hV
  rw [heD] at hD'
  have h₀ := norm_sub_le_norm_sub_add_norm_sub (test χ A) (test χ V) (test χ D)
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (test χ V) (test χ U) (test χ D)
  rw [norm_sub_rev (test χ A) (test χ V)] at h₀
  linarith only [hV,hD',h₀,h₅,ht q χ hq,ha,hb,hlk,hh]

end
end LoadTrial

/-!
# Unrestricted supply of comparison sets under ordinary prime sum control
-/
namespace LoadSupply
open Filter Finset Real LoadTrial RoundTests RoundRepair RoundApply TwistMask TwistBoost
  TwistLevels TwistStock SwapAveraging PairedAsymptotic CharacterTransfer ResidueSwap
  SemiprimeReduction PrimeStock PrimeTest
open scoped Classical
noncomputable section

theorem realize {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ Real.log N)
    {A D : Finset ℕ} (ha : A ⊆ range N) (hd : D ⊆ original N)
    {w v : ℕ → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hv : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a ∈ A, w a ≠ 0 → safe N a)
    {E : ℝ} (he : margin N ≤ E)
    (hm : 6*E ≤ mass A w) (ht : close (Real.sqrt N) E A D w v) :
    ∃ D' A', D' ⊆ original N ∧ (∀ a ∈ A', safe N a) ∧ D'.card = A'.card ∧
      mass A w / 2 ≤ (A'.card:ℝ) ∧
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
  have hp : 0 ≤ E := (abs_nonneg _).trans hx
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
  exact trim_both (hu.trans hd) hsafe hm hU (h₃.trans he) htest

theorem build (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℝ), 1 ≤ k → ∀ (A D : Finset ℕ), Stock N c k A D →
      trial N (err N (c+11)) (k*scale N/1024) := by
  filter_upwards [many,levels,estimates c] with N hP ht he
  intro k hk A D h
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
  obtain ⟨U,V,hu',hV,heq,hy',hh⟩ := LoadSupply.realize hn (show 2 ≤ L N by linarith)
    ha h.primes hu hv' hsafe hma hge hg
  have ht' : Tests ((c+11:ℕ):ℝ) N U V := by
    intro q _ χ hq
    rw [tolerance,Real.rpow_natCast]
    exact (hh q χ hq).trans herr
  have hc : 0 ≤ tolerance ((c+11:ℕ):ℝ) N := by
    rw [tolerance,Real.rpow_natCast]
    change 0 ≤ root N * L N ^ (c+11)
    positivity
  obtain ⟨S,hs,hS,hv''⟩ := LoadTrial.convert hu' hV heq hc ht'
  rw [tolerance,Real.rpow_natCast] at hS
  exact ⟨S,hs,hS,by linarith only [hm,hy',hv'']⟩

theorem abundant (d : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, Control N d → trial N (err N (2*d+16)) (K * scale N) := by
  let k := 1024*K+1
  filter_upwards [PrimeStock.supply d k,build (2*d+5)] with N hs hb
  intro hc
  obtain ⟨A,D,h⟩ := hs hc
  obtain ⟨S,hS,hT,hV⟩ := hb k (by unfold k; linarith) A D h
  have hp : 0 ≤ scale N := by unfold scale; positivity
  unfold k at hV
  exact ⟨S,hS,hT,by linarith only [hp,hV]⟩

end
end LoadSupply

/-!
# Extracting quantitative inequalities from any valid dual witness
-/
namespace LoadWeights
open Finset GlobalPairs GlobalChanges GlobalRows RoundTests GlobalCertificate
  SwapAveraging LoadPairs LoadPeak
open scoped Classical
noncomputable section

def cost {N : ℕ} (w : Index N → ℝ) := ∑ i : ↥(rows (Q N)), w (some i)
def dual {N : ℕ} (w : Index N → ℝ) := combined w (feature N)

theorem positive {N : ℕ} {w : Index N → ℝ}
    (hp : ∀ j, 0 ≤ w j) (hn : ∃ j, 0 < w j) :
    0 ≤ cost w ∧ 0 < cost w + w none := by
  obtain ⟨i,hi⟩ := hn
  have h := lt_of_lt_of_le hi (single_le_sum (s:=univ) (fun j _ => hp j) (mem_univ i))
  rw [Fintype.sum_option,add_comm] at h
  exact ⟨sum_nonneg fun i _ => hp _,h⟩

theorem prime_le {N : ℕ} {w : Index N → ℝ}
    (hp : ∀ j, 0 ≤ w j) (p : ℕ) (ha : p.Prime) : dual w p ≤ cost w := by
  unfold dual combined
  rw [Fintype.sum_option]
  simp only [feature,bad,ha,ite_true,mul_zero,zero_add,← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  have hh := (abs_le.mp (rows_bounded _ _ i.property p)).1
  linarith only [mul_le_mul_of_nonneg_left hh (hp (some i))]

theorem charge_le {N : ℕ} {w : Index N → ℝ} (hp : ∀ j, 0 ≤ w j)
    (hc : 0 ≤ cost w) (i : ℕ) (hi : i ∈ pairs N) : charge N (dual w) i ≤ cost w :=
  max_le hc ((min_le_left _ _).trans (prime_le hp _ (mem_filter.mp hi).2.1))

theorem composites {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioo 1 N) :
    ∑ i ∈ S, bad i = - ((S \ original N).card:ℝ) := by
  have he : S.filter (fun i => ¬ i.Prime) = S \ original N := by
    ext i
    simp only [mem_filter,mem_sdiff,original]
    exact ⟨fun h => ⟨h.1,fun hh => h.2 hh.2⟩,
      fun h => ⟨h.1,fun hh => h.2 ⟨hs h.1,hh⟩⟩⟩
  have h : (∑ i ∈ S, bad i) = ∑ _i ∈ S.filter (fun i => ¬ i.Prime), (-1:ℝ) := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by simp [bad,ite_not]
  rw [h,he]
  simp

theorem profit {N : ℕ} {w : Index N → ℝ} (hp : ∀ j, 0 ≤ w j) {B H E : ℝ}
    {S : Finset ℕ} (hs : S ⊆ Ioo 1 N) (ht : small N S E) :
    w none * (((S \ original N).card:ℝ) - H) + cost w * (B-E) ≤
    (∑ j, w j * target N B H j) + ∑ n ∈ S, dual w n := by
  unfold dual
  rw [← sum_id,Fintype.sum_option]
  apply add_le_add
  · rw [target]
    change _ ≤ w none * (-H - ∑ i ∈ S, bad i)
    rw [composites hs]
    exact le_of_eq (by ring)
  rw [cost,sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp _)
  simp only [feature,target]
  linarith only [ht i.val i.property]

theorem trial_gain {N : ℕ} {w : Index N → ℝ}
    (hp : ∀ j, 0 ≤ w j) (hc : 0 ≤ cost w) {B H E M : ℝ}
    (hw : (∑ j, w j * target N B H j) + peak N (dual w) ≤ 0)
    {S : Finset ℕ} (hs : relaxed N S) (ht : small N S E)
    (hm : M ≤ ((S \ original N).card:ℝ)) :
    w none * (M-H) + cost w * (B-E-1) ≤ ∑ i ∈ pairs N, charge N (dual w) i := by
  linarith only [profit (B:=B) (H:=H) hp hs.1 ht,hw,
    relaxed_bound hs hc (prime_le hp),mul_le_mul_of_nonneg_left hm (hp none)]

theorem missed_le {N : ℕ} {w : Index N → ℝ}
    (hp : ∀ j, 0 ≤ w j) {B H E : ℝ}
    (hw : (∑ j, w j * target N B H j) + peak N (dual w) ≤ 0)
    {S : Finset ℕ} (hs : admissible N S) (ht : small N S E) :
    (∑ i ∈ absent N S, charge N (dual w) i) + w none * ((S \ original N).card:ℝ) +
      cost w * (B-E) ≤ w none * H := by
  linarith only [profit (B:=B) (H:=H) hp hs.1 ht,hw,constrained hs (dual w)]

end
end LoadWeights

/-!
# A common weight on distinct, unordered prime pairs, independent of the swap
-/
namespace LoadMeasure
open Finset GlobalPairs GlobalRows GlobalCertificate LoadPairs LoadTrial LoadWeights
  SwapAveraging CharacterTransfer SemiprimeReduction
open scoped Classical
noncomputable section

def double (N : ℕ) (D : Finset ℕ) := (pairs N).filter fun i => i ∈ D ∧ N-i ∈ D

def measure (N : ℕ) (E T r : ℝ) (μ : ℕ → ℝ) : Prop :=
  (∀ i ∈ pairs N, μ i ∈ Set.Icc (0:ℝ) 1) ∧ T < ∑ i ∈ pairs N, μ i ∧
  ∀ S, admissible N S → small N S E →
    r * (∑ i ∈ absent N S, μ i) ≤ ∑ i ∈ pairs N, μ i

theorem extract {N : ℕ} {E E' B H M T r : ℝ}
    (ht : trial N E' M) (hw : witness N (feature N) (target N B H))
    (he : E ≤ B) (hg : T < B-E'-1) (hm : H < M) (hm' : r*H ≤ M-H)
    (hr : 0 ≤ r) (hT : 0 ≤ T) : ∃ μ, measure N E T r μ := by
  obtain ⟨S,hs,hS,hv⟩ := ht
  obtain ⟨w,hp,hn,hw⟩ := hw
  obtain ⟨hc,hpos⟩ := LoadWeights.positive hp hn
  have hl := trial_gain hp hc hw hs hS hv
  have h₁ := mul_nonneg (hp none) (sub_nonneg.mpr hm.le)
  have hj : 0 < cost w := by
    by_contra! hh
    have hz := le_antisymm hh hc
    have hn' : 0 < w none := by linarith only [hpos,hz]
    have hu : ∑ i ∈ pairs N, charge N (dual w) i ≤ 0 :=
      sum_nonpos fun i hi => (charge_le hp hc i hi).trans hh
    rw [hz,zero_mul,add_zero] at hl
    exact (mul_pos hn' (sub_pos.mpr hm)).not_ge (hl.trans hu)
  have hh := mul_lt_mul_of_pos_left hg hj
  refine ⟨fun i => charge N (dual w) i / cost w,?_,?_,?_⟩
  · intro i hi
    exact ⟨div_nonneg (nonneg _ _ _) hc,(div_le_one hj).mpr (charge_le hp hc i hi)⟩
  · rw [← sum_div,lt_div_iff₀ hj]
    linarith only [hh,hl,h₁]
  intro U hu hu'
  rw [← sum_div,← sum_div,← mul_div_assoc,div_le_div_iff_of_pos_right hj]
  have hv' := missed_le hp hw hu hu'
  have hu'' : (∑ i ∈ absent N U, charge N (dual w) i) ≤ w none * H := by
    linarith only [hv',mul_nonneg (hp none)
      (Nat.cast_nonneg (α:=ℝ) (U \ original N).card),mul_nonneg hc (sub_nonneg.mpr he)]
  linarith only [mul_le_mul_of_nonneg_left hu'' hr,mul_le_mul_of_nonneg_left hm' (hp none),
    hl,mul_nonneg hc (hT.trans hg.le)]

theorem double_eq {N : ℕ} {S : Finset ℕ} :
    double N (original N \ S) = absent N S := by
  ext i
  by_cases h : i ∈ pairs N
  · obtain ⟨hi,hp,hq⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := slot hi
    have hx : i ∈ original N := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp.one_lt,by omega⟩,hp⟩
    have hy : N-i ∈ original N := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hq.one_lt,by omega⟩,hq⟩
    simp [double,absent,h,hx,hy]
  simp [double,absent,h]

theorem universal {N : ℕ} {E T r C : ℝ} {μ : ℕ → ℝ} (h : measure N E T r μ)
    {D A : Finset ℕ} (hs : Shape N D A) (ht : Tests C N D A)
    (hc : tolerance C N ≤ E) :
    r * (∑ i ∈ double N D, μ i) ≤ ∑ i ∈ pairs N, μ i := by
  obtain ⟨S,hS,rfl,rfl,he⟩ := GlobalChanges.recover hs
  have hp : 0 ≤ tolerance C N := by unfold tolerance; positivity
  rw [double_eq]
  exact h.2.2 S hS (fun f hf => (of_test he ht hp f hf).trans hc)

end
end LoadMeasure

/-!
# An unconditional alternative, including a single weight that works for all swaps
-/
namespace LoadAlternative
open Filter Finset Real LoadPairs LoadTrial LoadMeasure GlobalRows GlobalCertificate
  GlobalBridge GlobalRepair TwistLevels TwistStock PrimeTest PrimeInverse
  SwapAveraging SemiprimeReduction CharacterTransfer PairedAsymptotic
open scoped Classical
noncomputable section

def large (N c : ℕ) (B : ℝ) : Prop :=
  ∃ D A, Shape N D A ∧ Tests (c:ℝ) N D A ∧ B*scale N < D.card

def common (N j : ℕ) (r : ℝ) : Prop := ∃ μ, measure N (err N j) (err N j) r μ

theorem mono_err {N a b : ℕ} (hl : 1 ≤ L N) (hab : a ≤ b) : err N a ≤ err N b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hab) (Real.sqrt_nonneg _)

theorem separator_or_swap (c : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, witness N (feature N) (target N (3*err N c) ((B+1)*scale N)) ∨
      large N (c+11) B := by
  filter_upwards [estimates c,GlobalRepair.enough] with N ht hp
  obtain ⟨hl,_,_,_,hm,_,he',_,hf⟩ := ht
  have hn' : 4 ≤ N := by omega
  have hl' : 2 ≤ Real.log N := (show (2:ℝ) ≤ 64 by norm_num).trans hl
  have hu : err N c ≤ err N (c+10) := mono_err (by linarith) (by omega)
  have hv : loss N ≤ 2*err N (c+10) := by
    unfold loss
    unfold RoundTests.margin at hm
    linarith only [hm,mul_nonneg (Real.sqrt_nonneg N) (show 0 ≤ Real.log N by linarith)]
  have hz : 0 ≤ err N (c+10) := by unfold err root L; positivity
  have hc : 4*(3*err N c + loss N) ≤ tolerance ((c+11:ℕ):ℝ) N := by
    rw [tolerance,Real.rpow_natCast]
    change 4*(3*err N c + loss N) ≤ err N (c+11)
    linarith only [hu,hv,hz,he']
  by_cases h : large N (c+11) B
  · exact Or.inr h
  left
  apply complete hn'
  intro a b ha hb
  obtain ⟨D,A,hs,ht,hd⟩ := realize_swap hn' hl' hp hc ha hb
  exact h ⟨D,A,hs,ht,by linarith only [hu,hv,hz,hf,hd]⟩

theorem amplify (c j : ℕ) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    ∀ᶠ N : ℕ in atTop, trial N (err N c) ((r+2)*(B+1)*scale N) →
      common N j r ∨ large N (max c j+11) B := by
  filter_upwards [separator_or_swap (max c j) B,grow.eventually (eventually_ge_atTop 1),
    PrimeLayer.roots.eventually (eventually_gt_atTop 1),
    grow₂.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with N hw hl hn he hp
  intro hs
  rcases hw with hw|hw
  · have hf : 0 < scale N := by
      change 0 < (N:ℝ)*ell N^2/L N^3
      have hL : 0 < L N := by linarith
      positivity
    have hH : 0 < (B+1)*scale N := by positivity
    have hx : 1 < err N (max c j) :=
      hn.trans_le (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hl))
    have h₁ := mono_err hl (le_max_left c j)
    have h₂ := mono_err hl (le_max_right c j)
    have hz : 0 ≤ err N j := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)
    left
    refine extract hs hw (by linarith only [hx,h₂]) (by linarith only [hx,h₁,h₂]) ?_ ?_ hr hz
    · linarith only [hH,mul_nonneg hr hH.le]
    linarith only [hH]
  exact Or.inr hw

theorem alternative (d j : ℕ) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    ∀ᶠ N : ℕ in atTop, outlier N d ∨ common N j r ∨ large N (max (2*d+16) j+11) B := by
  filter_upwards [LoadSupply.abundant d ((r+2)*(B+1)) (by positivity),
    amplify (2*d+16) j hB hr] with N hu ha
  by_cases h : Control N d
  · exact Or.inr (ha (hu h))
  exact Or.inl (outside_iff.mpr h)

theorem upper (h : Published) (c : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ large N c B := by
  obtain ⟨B,H,hB,_,ht⟩ := h (c:ℝ) (by positivity)
  refine ⟨B,hB,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)]
    with N hn
  rintro he ⟨D,A,hs,ht',hh⟩
  have hu := ht N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht'
  exact hh.not_ge (hu.trans_eq (by unfold scale; ring))

theorem required (h : Published) (d j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ N : ℕ in atTop, Even N → Control N d → common N j r := by
  obtain ⟨B,hB,hu⟩ := upper h (max (2*d+16) j+11)
  filter_upwards [hu,alternative d j hB.le hr] with N hv ha
  intro he hc
  exact (ha.resolve_left (fun ht => outside_iff.mp ht hc)).resolve_right (hv he)

theorem uniform (h : Published) (hs : Cancellation) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ N : ℕ in atTop, Even N → common N j r := by
  obtain ⟨d,hd⟩ := hs
  filter_upwards [hd,required h d j hr] with N hc hu
  exact fun he => hu he hc

end
end LoadAlternative

/-!
# Many of the same prime pairs are split by every member of any fixed family
-/
namespace LoadCommon
open Finset Filter Real GlobalRows LoadMeasure LoadPairs LoadAlternative
  PrimeInverse PrimeTest TwistLevels CharacterTransfer SwapAveraging SemiprimeReduction
open scoped Classical
noncomputable section

def shared {k : ℕ} (N : ℕ) (D : Fin k → Finset ℕ) :=
  (pairs N).filter fun i => ∀ a, i ∉ double N (D a)

theorem exactly_one {k N : ℕ} {D A : Fin k → Finset ℕ}
    (hs : ∀ a, Shape N (D a) (A a)) {p : ℕ} (hp : p ∈ shared N D) :
    p.Prime ∧ (N-p).Prime ∧ p < N-p ∧ ∀ a, (p ∈ D a ↔ N-p ∉ D a) := by
  obtain ⟨hm,hn⟩ := mem_filter.mp hp
  obtain ⟨hx,hu,hv⟩ := mem_filter.mp hm
  have hh := GlobalPairs.slot hx
  refine ⟨hu,hv,by omega,fun a => ⟨fun h h' => hn a (mem_filter.mpr ⟨hm,h,h'⟩),?_⟩⟩
  intro h
  by_contra hc
  have h₁ : p ∈ original N := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hu.one_lt,by omega⟩,hu⟩
  have h₂ : N-p ∈ original N := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hv.one_lt,by omega⟩,hv⟩
  exact (hs a).2.2.2 p (mem_union_left _ (mem_sdiff.mpr ⟨h₁,hc⟩)) (N-p)
    (mem_union_left _ (mem_sdiff.mpr ⟨h₂,h⟩)) (by omega)

theorem add_up {k N : ℕ} (D : Fin k → Finset ℕ) {μ : ℕ → ℝ}
    (hp : ∀ i ∈ pairs N, μ i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ pairs N, μ i) ≤ ((shared N D).card:ℝ) +
      ∑ a, ∑ i ∈ double N (D a), μ i := by
  have h (i : ℕ) (hi : i ∈ pairs N) :
      μ i ≤ (if (∀ a, i ∉ double N (D a)) then 1 else 0) +
        ∑ a, if i ∈ D a ∧ N-i ∈ D a then μ i else 0 := by
    have hh (a : Fin k) (_ : a ∈ univ) :
        (0:ℝ) ≤ if i ∈ D a ∧ N-i ∈ D a then μ i else 0 := by
      split
      · exact (hp i hi).1
      exact le_rfl
    split
    next => exact (hp i hi).2.trans (le_add_of_nonneg_right (sum_nonneg hh))
    next he =>
      push Not at he
      obtain ⟨a,ha⟩ := he
      rw [zero_add]
      exact le_trans (le_of_eq (ite_eq_left_iff.mpr (fun h => (h (mem_filter.mp ha).2).elim)).symm)
        (single_le_sum hh (mem_univ a))
  have hu := sum_le_sum h
  rw [sum_add_distrib,sum_boole,sum_comm (s:=pairs N)] at hu
  simpa only [shared,double,sum_filter] using hu

theorem count {k N : ℕ} {E T C : ℝ} {μ : ℕ → ℝ}
    (h : measure N E T (2*(k:ℝ)+1) μ) (hc : tolerance C N ≤ E)
    {D A : Fin k → Finset ℕ} (hs : ∀ a, Shape N (D a) (A a))
    (ht : ∀ a, Tests C N (D a) (A a)) :
    T < 2*((shared N D).card:ℝ) := by
  have h₁ := sum_le_sum (s:=univ) (fun a _ => universal h (hs a) (ht a) hc)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have h₂ := add_up D h.1
  have hp : 0 < 2*(k:ℝ)+1 := by positivity
  have hW : 0 ≤ ∑ i ∈ pairs N, μ i := sum_nonneg fun i hi => (h.1 i hi).1
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hp.le,hW,mul_lt_mul_of_pos_left h.2.1 hp]

def overlap (N k j : ℕ) : Prop :=
  ∀ D A : Fin k → Finset ℕ, (∀ a, Shape N (D a) (A a)) →
    (∀ a, Tests (j:ℝ) N (D a) (A a)) → err N j < ((shared N D).card:ℝ)

theorem of_common {N j k : ℕ} (hl : 2 ≤ L N) (h : common N (j+1) (2*(k:ℝ)+1)) :
    overlap N k j := by
  obtain ⟨μ,hu⟩ := h
  have hb : 2*err N j ≤ err N (j+1) := by
    have hr : 0 ≤ root N := Real.sqrt_nonneg _
    unfold err
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ root N * L N^j by positivity)]
  have hc : tolerance (j:ℝ) N ≤ err N (j+1) := by
    rw [tolerance,Real.rpow_natCast]
    exact mono_err (by linarith only [hl]) (by omega)
  intro D A hs ht
  linarith only [hb,count hu hc hs ht]

theorem alternative (d j k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, outlier N d ∨ overlap N k j ∨ large N (max (2*d+16) (j+1)+11) B := by
  filter_upwards [LoadAlternative.alternative d (j+1) hB (by positivity : 0 ≤ 2*(k:ℝ)+1),
    grow.eventually (eventually_ge_atTop 2)] with N h hl
  exact h.imp_right (fun h' => h'.imp_left (of_common hl))

theorem required (h : Published) (d j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → Control N d → overlap N k j := by
  filter_upwards [LoadAlternative.required h d (j+1) (by positivity : 0 ≤ 2*(k:ℝ)+1),
    grow.eventually (eventually_ge_atTop 2)] with N hu hl
  exact fun he hc => of_common hl (hu he hc)

theorem simultaneous (h : Published) (hs : Cancellation) (j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → overlap N k j := by
  obtain ⟨d,hd⟩ := hs
  filter_upwards [hd,required h d j k] with N hc hu
  exact fun he => hu he hc

theorem refutation (d j k : ℕ)
    (h : ∃ᶠ N : ℕ in atTop, Even N ∧ Control N d ∧ ¬ overlap N k j) :
    ¬ Published := by
  intro ht
  obtain ⟨N,⟨he,hc,hr⟩,hn⟩ := (h.and_eventually (required ht d j k)).exists
  exact hr (hn he hc)

end
end LoadCommon

/-!
# Sieve bound before imposing any condition on sums of two elements

The transfer and energy argument of GoldbachCertificates only needs the three
elementary assumptions in exchange below. This version makes that explicit.
-/
namespace LooseSieve
open Filter Finset Real SwapAveraging SemiprimeReduction CharacterTransfer
  PeriodicSieve PairedAsymptotic PairedBound
noncomputable section

def exchange (N : ℕ) (D A : Finset ℕ) : Prop :=
  (∀ p ∈ D, p.Prime ∧ p < N) ∧
  (∀ a ∈ A, 2 ≤ a ∧ a < N ∧ ¬a.Prime) ∧ D.card = A.card

theorem discrepancy {C : ℝ} {N : ℕ} {D A : Finset ℕ} (hs : exchange N D A)
    (ht : Tests C N D A) {q r : ℕ} (hq : 0 < q) (hb : (q:ℝ) ≤ Real.sqrt N)
    (hr : r < q) :
    |((fiber q r D).card:ℝ) - ((fiber q r A).card:ℝ)| ≤ tolerance C N + 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hB := (norm_nonneg _).trans (ht q 1 hb)
  by_cases hc : r.Coprime q
  · rw [abs_sub_comm]
    exact (unit_discrepancy hr hc (fun χ => ht q χ hb)).trans (by linarith)
  obtain ⟨p,hp,hpr,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hle : (p:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hpq
  have ha : ((fiber q r A).card:ℝ) ≤ tolerance C N + 1 :=
    (Nat.cast_le.mpr (card_le_card (nonunit_subset hpr hpq A))).trans
      (prime_fiber hp (hle.trans hb) (fun d hd => (hs.1 d hd).1) hs.2.2 (pass ht))
  have hsub : fiber q r D ⊆ {p} := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (nonunit_subset hpr hpq D hd)
    exact mem_singleton.mpr (((hs.1 d h₁).1.eq_one_or_self_of_dvd _ h₂).resolve_left
      hp.ne_one).symm
  have hd : ((fiber q r D).card:ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card hsub).trans_eq (card_singleton _)
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (fiber q r D).card],
    by linarith [Nat.cast_nonneg (α:=ℝ) (fiber q r A).card]⟩

theorem component_transfer {C : ℝ} {N q : ℕ} {D A : Finset ℕ} (hs : exchange N D A)
    (ht : Tests C N D A) (hq : 0 < q) (hb : (q:ℝ) ≤ Real.sqrt N)
    {g : ℕ → ℝ} (hg : PeriodicAt q g) {M : ℝ} (hu : ∀ n, |g n| ≤ M) :
    (∑ n ∈ D, g n) - (∑ n ∈ A, g n) ≤ (q:ℝ) * ((tolerance C N + 1) * M) := by
  rw [by_class hq hg,by_class hq hg,← sum_sub_distrib]
  have h (r : ℕ) (hr : r ∈ range q) :
      (fiber q r D).card * g r - (fiber q r A).card * g r ≤ (tolerance C N+1)*M := by
    rw [← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (discrepancy hs ht hq hb (mem_range.mp hr)) (hu r) (abs_nonneg _)
        ((abs_nonneg _).trans (discrepancy hs ht hq hb (mem_range.mp hr))))
  simpa using sum_le_sum h

theorem transfer {Q : ℕ} (k : Kernel Q) {C : ℝ} {N : ℕ} {D A : Finset ℕ}
    (hs : exchange N D A) (ht : Tests C N D A) (hb : (Q:ℝ) ≤ Real.sqrt N) :
    ∑ n ∈ D, k.weight n ≤ (∑ n ∈ A, k.weight n) +
      (Q:ℝ)^4 * (tolerance C N + 1) := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ n ∈ D, k.term q n) - (∑ n ∈ A, k.term q n) ≤
        (Q:ℝ)*((tolerance C N+1)*(Q:ℝ)^2) := by
    have hq' : (q:ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).2
    have hB := (norm_nonneg _).trans (ht 1 1 (by
      have h1 : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      simpa using h1.trans (hq'.trans hb)))
    exact (component_transfer hs ht (mem_Icc.mp hq).1 (hq'.trans hb) (k.periodic q hq)
      (k.bound q hq)).trans (mul_le_mul_of_nonneg_right hq' (by positivity))
  unfold PeriodicSieve.Kernel.weight
  rw [sum_comm,sum_comm (s:=A),← sub_le_iff_le_add',← sum_sub_distrib]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  simp
  ring

theorem outside {N : ℕ} {C U : ℝ} {D A : Finset ℕ}
    (hs : exchange N D A) (ht : CharacterTransfer.Tests C N D A)
    (h₁ : lower U N ≤ Real.sqrt N) (hl : 1 ≤ Real.log N)
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    ((A \ core U N A).card:ℝ) ≤ lower U N * (tolerance C N + 1) := by
  have ha := hs.2.1
  have hd : ∀ d ∈ D, d.Prime := fun d h => (hs.1 d h).1
  have he := hs.2.2
  let y := ⌊lower U N⌋₊
  let s := y.primesLE
  let f := fun p => A.filter (fun a => p ∣ a)
  have cover : A ⊆ core U N A ∪ s.biUnion f := by
    intro n h
    obtain ⟨h₂',h₃,h₄⟩ := ha n h
    by_cases hy : lower U N < n.minFac
    · exact mem_union_left _ (mem_core.mpr ⟨h,central_of_large_minFac h₂' h₃ h₄ hb hy⟩)
    · have hp : n.minFac ∈ s :=
        Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_gt hy),Nat.minFac_prime (by omega)⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,hp,mem_filter.mpr ⟨h,Nat.minFac_dvd _⟩⟩)
  have hlow : 0 ≤ lower U N := by
    have : 0 < Real.log N := by linarith
    unfold lower smoothScale
    positivity
  have hy : (y:ℝ) ≤ lower U N := Nat.floor_le hlow
  have hcard : s.card ≤ y := by
    have hsub : s ⊆ Icc 1 y := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card hsub
  have hsum : (∑ p ∈ s, ((f p).card : ℝ)) ≤ lower U N * (tolerance C N + 1) := by
    calc
      _ ≤ ∑ _p ∈ s, (tolerance C N + 1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
        have hle' : (p:ℝ) ≤ y := by exact_mod_cast hle
        exact prime_fiber hp' (hle'.trans (hy.trans h₁)) hd he (CharacterTransfer.pass ht)
      _ = (s.card:ℝ) * (tolerance C N + 1) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((show (s.card:ℝ) ≤ y by exact_mod_cast hcard).trans hy)
          (by have : 0 < Real.log N := by linarith
              unfold tolerance; positivity)
  have hsub : A \ core U N A ⊆ s.biUnion f := by
    intro a h
    obtain ⟨ha,hc⟩ := mem_sdiff.mp h
    exact (mem_union.mp (cover ha)).resolve_left hc
  have hh := (card_le_card hsub).trans card_biUnion_le
  exact le_trans (by exact_mod_cast hh : ((A \ core U N A).card:ℝ) ≤
    ∑ p ∈ s, ((f p).card : ℝ)) hsum

theorem outside_weight {N Q : ℕ} {C U : ℝ} {D A : Finset ℕ} (k : Kernel Q)
    (hs : exchange N D A) (ht : CharacterTransfer.Tests C N D A)
    (h₁ : lower U N ≤ Real.sqrt N) (hl : 1 ≤ Real.log N)
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    ∑ n ∈ A \ core U N A, k.weight n ≤ Real.sqrt (lower U N * (tolerance C N + 1) *
      ∑ n ∈ range N, (k.weight n)^2) := by
  let S := A \ core U N A
  have hsub : S ⊆ range N := by
    intro n hn
    exact mem_range.mpr (hs.2.1 n (mem_sdiff.mp hn).1).2.1
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) k.weight
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  apply Real.le_sqrt_of_sq_le
  refine hh.trans ?_
  have hsize := outside hs ht h₁ hl hb
  exact mul_le_mul hsize (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hsize)

theorem paired_le {N Q : ℕ} {D A : Finset ℕ} {k : Kernel Q}
    (hs : exchange N D A) (hk : Majorizes N k) :
    ((paired N D).card:ℝ) ≤ 2*(Q:ℝ) + ∑ d ∈ D, k.weight d := by
  let F := paired N D
  let G := F.filter (fun d => Q < d ∧ Q < N-d)
  have hsml : F ⊆ Icc 1 Q ∪ (Icc 1 Q).image (fun d => N-d) ∪ G := by
    intro d hd
    obtain ⟨hm,hq⟩ := mem_filter.mp hd
    obtain ⟨hpr,hlt⟩ := hs.1 d hm
    by_cases hs₁ : Q < d
    · by_cases hs₂ : Q < N-d
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,hs₁,hs₂⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨N-d,
          mem_Icc.mpr ⟨hq.pos,le_of_not_gt hs₂⟩,by omega⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hpr.pos,le_of_not_gt hs₁⟩))
  have hsz : F.card ≤ 2*Q + G.card := by
    refine (card_le_card hsml).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [two_mul]
  have hg : G ⊆ D := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hsum : (G.card:ℝ) ≤ ∑ d ∈ D, k.weight d := by
    have hh : ∑ _d ∈ G, (1:ℝ) ≤ ∑ d ∈ G, k.weight d := by
      refine sum_le_sum (fun d hd => ?_)
      obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hd
      have hp := hs.1 d (hg hd)
      exact hk d hp.1 hp.2 (mem_filter.mp hm).2 h₁ h₂
    simpa using hh.trans (sum_le_sum_of_subset_of_nonneg hg (fun n _ _ => k.positive n))
  exact le_trans (by exact_mod_cast hsz : (F.card:ℝ) ≤ 2*(Q:ℝ)+G.card)
    (add_le_add le_rfl hsum)

theorem weighted_bound {N Q : ℕ} {C U E : ℝ} {D A : Finset ℕ} {k : Kernel Q}
    (hs : exchange N D A) (ht : Tests C N D A)
    (hN : (1:ℝ) < N) (hlog : 1 ≤ Real.log N)
    (hy : (Q:ℝ) ≤ lower U N) (hy' : 0 < lower U N)
    (hhi : lower U N ≤ Real.sqrt N)
    (hl : Real.log N/3 ≤ Real.log (lower U N))
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N)
    (hE : 0 ≤ E) (he : k.energy ≤ E) :
    2*(Q:ℝ) + (∑ d ∈ D, k.weight d) ≤ 2*(Q:ℝ) +
      (Real.sqrt (lower U N * (tolerance C N + 1) *
        ∑ n ∈ range N, (k.weight n)^2) +
      ((6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower U N) (Real.sqrt N) +
       Real.sqrt N*(Q:ℝ)^4) + (Q:ℝ)^4 * (tolerance C N + 1)) := by
  refine add_le_add le_rfl
    ((transfer k hs ht (hy.trans hhi)).trans (add_le_add ?_ le_rfl))
  have hsub : core U N A ⊆ A := fun _ h => (mem_core.mp h).1
  rw [← sum_sdiff hsub]
  exact add_le_add (outside_weight k hs ht hhi hlog hb)
    (WeightedCore.core_bound k hN hy hy' hl hs.2.1 hE he)

theorem uniform {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (Q : ℕ) (k : Kernel Q),
      (Q:ℝ)^8 ≤ Real.sqrt N →
      k.energy ≤ M * Real.log (Real.log N) / (Real.log N)^2 →
      ∑ n ∈ range N, (k.weight n)^2 ≤ (N:ℝ)*(Real.log N)^256 →
      (Q:ℝ) ≤ lower (C+260) N ∧
      ∀ D A : Finset ℕ, exchange N D A → Tests C N D A →
        2*(Q:ℝ) + (∑ d ∈ D, k.weight d) ≤ B*scale N := by
  let U := C + 260
  have hU : 0 ≤ U := by unfold U; linarith
  refine ⟨10+6*M*(2*U+12),by positivity,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [scale_bound U,CapacityUpper.lower_wide U,
    (CapacityUpper.lower_grows U).eventually (eventually_ge_atTop K),
    hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1,absorb] with N hb hwide hy hl hll hn hab
  intro Q k hQ hE hS
  change 1 ≤ Real.log N at hl
  change 1 ≤ Real.log (Real.log N) at hll
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl' : 0 < Real.log N := by linarith
  have hll' : 0 < Real.log (Real.log N) := by linarith
  have hh := (price hU hl hN.le).1
  have hcut := wide_cut hU hl hQ hb
  have hlow : (Q:ℝ) ≤ lower U N := by
    refine le_trans ?_ hcut
    rcases Q.eq_zero_or_pos with h|h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h : (1:ℝ) ≤ Q) (by decide)
  refine ⟨hlow,?_⟩
  intro D A hs ht
  have hw := (hband _ hy _ hh).2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower U N) (Real.sqrt N) ≤
      (2*U+12) * Real.log (Real.log N) := by linarith
  have hfin := weighted_bound hs ht hN hl hlow (by linarith) hh hwide hb
    (by positivity) hE
  have htail := tail_cost hC hl hN.le hS
  have ho := overhead hC (show C ≤ U by unfold U; linarith) hl hN.le hcut
  have hmain := main_cost hM.le hl hll hweight
  have hab' : 2*(N:ℝ)/(Real.log N)^4 ≤ 2*scale N := hab.trans_eq (by unfold scale; ring)
  change Real.sqrt (lower U N * (tolerance C N + 1) * _) ≤ _ at htail
  rw [show 8*(N:ℝ)/(Real.log N)^4 = 4 * (2*(N:ℝ)/(Real.log N)^4) by ring] at ho
  linarith only [hfin,htail,ho,hmain,hab']

theorem paired_estimate {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, exchange N D A → Tests C N D A →
        ((paired N D).card:ℝ) ≤ M*scale N := by
  obtain ⟨M,hM,hkern⟩ := ExplicitCertificates.supply
  obtain ⟨B,hB,h⟩ := uniform hC hM
  refine ⟨B,hB,?_⟩
  filter_upwards [h,hkern] with N h₁ h₂
  intro he D A hs ht
  obtain ⟨Q,k,hQ,hmaj,hE,hS⟩ := h₂ he
  exact (paired_le hs hmaj).trans ((h₁ Q k hQ hE hS).2 D A hs ht)

end
end LooseSieve

/-!
# The family of sets to which the pair inequality will be applied
-/
namespace RateDomain
open Finset GlobalPairs GlobalChanges GlobalRows LoadPairs SwapAveraging
  SemiprimeReduction CharacterTransfer PairedBound LooseSieve
open scoped Classical
noncomputable section

def loose (C : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Ioo 1 N ∧ S.card = (original N).card ∧ Tests C N (original N \ S) (S \ original N)

def score (N : ℕ) (H : ℝ) (w : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ((S \ original N).card:ℝ) + (∑ i ∈ absent N S, (w i:ℝ)) ≤
    H + ∑ i ∈ twice N S, (w i:ℝ)

def schedule (N : ℕ) (U : Finset ℕ) (E : ℝ) (w : ℕ → ℕ) : Prop :=
  (∀ i, i ∉ U → w i = 0) ∧ ∀ i, (w i:ℝ)*E ≤ N

theorem basic {N : ℕ} {S : Finset ℕ} {C : ℝ} (hs : loose C N S) :
    exchange N (original N \ S) (S \ original N) := by
  refine ⟨?_,?_,balance hs.2.1⟩
  · intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact ⟨hp,(mem_Ioo.mp hm).2⟩
  intro a ha
  obtain ⟨hm,hp⟩ := mem_sdiff.mp ha
  exact ⟨(mem_Ioo.mp (hs.1 hm)).1,(mem_Ioo.mp (hs.1 hm)).2,
    fun h => hp (mem_filter.mpr ⟨hs.1 hm,h⟩)⟩

theorem size_le {N : ℕ} {S : Finset ℕ} {C : ℝ} (hs : loose C N S) :
    ((S \ original N).card:ℝ) ≤ N :=
  Nat.cast_le.mpr (by
    have hh := card_le_card (show S \ original N ⊆ Ioo 1 N from sdiff_subset.trans hs.1)
    rw [Nat.card_Ioo] at hh
    omega)

theorem get_primes {N i : ℕ} (h : i ∈ pairs N) :
    i ∈ original N ∧ N-i ∈ original N ∧ N-(N-i) = i := by
  obtain ⟨hm,hp,hq⟩ := mem_filter.mp h
  have := slot hm
  exact ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp.one_lt,by omega⟩,hp⟩,
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨hq.one_lt,by omega⟩,hq⟩,by omega⟩

theorem vacant_le {N : ℕ} {S : Finset ℕ} {C : ℝ} (hs : loose C N S) :
    ((absent N S).card:ℝ) ≤ (S \ original N).card := by
  rw [← balance hs.2.1]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  obtain ⟨hm,hh,_⟩ := mem_filter.mp hi
  exact mem_sdiff.mpr ⟨(get_primes hm).1,hh⟩

theorem retained {N : ℕ} {U : Finset ℕ} (hu : U ⊆ pairs N) (S : Finset ℕ) :
    (U.card:ℝ) ≤ ((twice N S ∩ U).card:ℝ) + 2*((paired N (original N \ S)).card:ℝ) := by
  let D := paired N (original N \ S)
  have h : U ⊆ (twice N S ∩ U) ∪ (D ∪ D.image (fun i => N-i)) := by
    intro i hi
    obtain ⟨hp,hq,he⟩ := get_primes (hu hi)
    by_cases h₁ : i ∈ S
    · by_cases h₂ : N-i ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hu hi,h₁,h₂⟩,hi⟩)
      have hh : N-i ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq,h₂⟩,by rw [he]; exact (mem_filter.mp hp).2⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨N-i,hh,he⟩))
    exact mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,h₁⟩,(mem_filter.mp hq).2⟩))
  have hv : U.card ≤ (twice N S ∩ U).card + (D.card + D.card) := by
    apply (card_le_card h).trans
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _
  rw [two_mul]
  exact_mod_cast hv

theorem conclude {N : ℕ} {C H : ℝ} {w : ℕ → ℕ}
    (hp : ∀ S, loose C N S → relaxed N S → score N H w S)
    {D A : Finset ℕ} (hs : Shape N D A) (ht : Tests C N D A) :
    (D.card:ℝ) ≤ H := by
  obtain ⟨S,hS,rfl,rfl,he⟩ := recover hs
  have hh : relaxed N S := ⟨hS.1,fun i hi j hj e => (hS.2 i hi j hj e).elim⟩
  have h := hp S ⟨hS.1,he,ht⟩ hh
  have hz : twice N S = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro i hi
    obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hi
    have := slot (mem_filter.mp hm).1
    exact hS.2 i h₁ _ h₂ (by omega)
  rw [score,hz,sum_empty,add_zero] at h
  rw [balance he]
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans h

end
end RateDomain

/-!
# A constant integer price on any sufficiently large collection of prime pairs
-/
namespace RateUniform
open Filter Finset Real RateDomain LoadPairs LoadAlternative SemiprimeReduction
  SwapAveraging CharacterTransfer PairedBound PairedAsymptotic TwistLevels
open scoped Classical
noncomputable section

def flatRate (N : ℕ) (U : Finset ℕ) (i : ℕ) : ℕ :=
  if i ∈ U then ⌈(N:ℝ)/scale N⌉₊ else 0

theorem pay (N : ℕ) (U V : Finset ℕ) :
    (∑ i ∈ V, (flatRate N U i:ℝ)) = ((V ∩ U).card:ℝ) * ⌈(N:ℝ)/scale N⌉₊ := by
  simp [flatRate,sum_ite_mem]

theorem absent_paired (N : ℕ) (S : Finset ℕ) :
    absent N S ⊆ paired N (original N \ S) := by
  intro i hi
  obtain ⟨hm,h,_⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(get_primes hm).1,h⟩,(mem_filter.mp hm).2.2⟩

theorem works {N : ℕ} {C B : ℝ} {U S : Finset ℕ} (hs : loose C N S)
    (hB : ((paired N (original N \ S)).card:ℝ) ≤ B*scale N) (hf : 0 < scale N)
    (hu : U ⊆ pairs N) (hk : (3*B+1)*scale N ≤ U.card) :
    score N 0 (flatRate N U) S := by
  have hh : ((absent N S ∩ U).card:ℝ) ≤ ((paired N (original N \ S)).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (inter_subset_left.trans (absent_paired _ _)))
  have h : ((absent N S ∩ U).card:ℝ) + scale N ≤ (twice N S ∩ U).card := by
    linarith only [hh,hB,hk,retained hu S]
  have hp := (div_le_iff₀ hf).mp (Nat.le_ceil ((N:ℝ)/scale N))
  have ht := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) ⌈(N:ℝ)/scale N⌉₊)
  rw [score,pay,pay]
  linarith only [ht,hp,RateDomain.size_le hs]

theorem price_bound {N j : ℕ} (he : 4 * err N j ≤ scale N)
    (hf : 0 < scale N) (hu : scale N ≤ N) (U : Finset ℕ) :
    schedule N U (err N j) (flatRate N U) := by
  refine ⟨fun i hi => ite_eq_right hi,fun i => ?_⟩
  unfold flatRate
  split
  · have h₂ := (lt_div_iff₀ hf).mp (show (⌈(N:ℝ)/scale N⌉₊:ℝ) - 1 < (N:ℝ)/scale N by
      linarith only [Nat.ceil_lt_add_one (show 0 ≤ (N:ℝ)/scale N by positivity)])
    have h₃ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) ⌈(N:ℝ)/scale N⌉₊)
    linarith only [hu,h₂,h₃,Nat.cast_nonneg (α:=ℝ) N]
  simp

theorem parameter (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ L N ∧ 0 < scale N ∧ 4*err N j ≤ scale N ∧ scale N ≤ N := by
  filter_upwards [TwistStock.estimates j,SparseLength.scale_le 1,eventually_gt_atTop 0]
    with N ht hN hn
  obtain ⟨hl,_,he,_,_,_,_,_,hf⟩ := ht
  have hL : 1 ≤ L N := by linarith
  have hp : 0 < L N := by linarith
  have h₁ : 0 < scale N := by
    change 0 < (N:ℝ)*ell N^2/L N^3
    have : 0 < ell N := by linarith
    positivity
  have h₂ : 0 ≤ err N j := by unfold err root; positivity
  have h₃ : err N j ≤ err N (j+10) := mono_err hL (by omega)
  rw [one_mul] at hN
  exact ⟨hL,h₁,by linarith only [hf,h₂,h₃],hN⟩

theorem many {C : ℝ} (hc : 0 ≤ C) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ U ⊆ pairs N, K*scale N ≤ U.card →
        schedule N U (err N j) (flatRate N U) ∧
        ∀ S, loose C N S → score N 0 (flatRate N U) S := by
  obtain ⟨B,hB,h⟩ := LooseSieve.paired_estimate hc
  refine ⟨3*B+1,by positivity,?_⟩
  filter_upwards [h,parameter j] with N ha ht
  intro he U hu hk
  obtain ⟨_,hf,hg,hh⟩ := ht
  exact ⟨price_bound hg hf hh _,fun _ hs => works hs (ha he _ _ (basic hs) hs.2.2) hf hu hk⟩

end
end RateUniform

/-!
# Removing all dual variables except one nonnegative integer per prime pair
-/
namespace RateRound
open Finset GlobalPairs GlobalRows GlobalCertificate LoadPairs LoadWeights
  RateDomain SwapAveraging SemiprimeReduction
open scoped Classical
noncomputable section

def integer (N : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  if i ∈ pairs N then ⌈2*x i⌉₊ else 0

theorem round_bound {N : ℕ} {x : ℕ → ℝ} (hx : ∀ i ∈ pairs N, 0 ≤ x i)
    {U : Finset ℕ} (hu : U ⊆ pairs N) :
    2*(∑ i ∈ U, x i) ≤ ∑ i ∈ U, (integer N x i:ℝ) ∧
      (∑ i ∈ U, (integer N x i:ℝ)) ≤ 2*(∑ i ∈ U, x i) + U.card := by
  rw [mul_sum]
  constructor
  · exact sum_le_sum fun i hi => by
      rw [integer,ite_eq_left (hu hi)]
      exact Nat.le_ceil _
  have hi (i : ℕ) (h : i ∈ U) : (integer N x i:ℝ) ≤ 2*x i + 1 := by
    rw [integer,ite_eq_left (hu h)]
    exact (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (hx i (hu h)))).le
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hi

theorem to_score {N : ℕ} {x : ℕ → ℝ} (hx : ∀ i ∈ pairs N, 0 ≤ x i)
    {C H : ℝ} {S : Finset ℕ} (hs : loose C N S)
    (h : ((S \ original N).card:ℝ) + ∑ i ∈ absent N S, x i ≤ H + ∑ i ∈ twice N S, x i) :
    score N (2*H) (integer N x) S := by
  have h₁ := (round_bound hx (show absent N S ⊆ pairs N from filter_subset _ _)).2
  have h₂ := (round_bound hx (show twice N S ⊆ pairs N from filter_subset _ _)).1
  unfold score
  linarith only [h,h₁,h₂,vacant_le hs]

theorem limited {N : ℕ} {x : ℕ → ℝ} {E : ℝ} (he : 0 < E) (hN : 4*E ≤ N)
    (hx : ∀ i ∈ pairs N, 0 ≤ x i) (hc : ∀ i ∈ pairs N, x i * (4*E) ≤ N) :
    schedule N (pairs N) E (integer N x) := by
  refine ⟨fun i hi => ite_eq_right hi,fun i => ?_⟩
  unfold integer
  split
  next h =>
    have hh := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hx i h))
    linarith only [hN,hc i h,mul_lt_mul_of_pos_right hh he,he]
  simp

theorem prepare {N : ℕ} {E B H C : ℝ} (he : 0 < E) (hN : 4*E ≤ N) (hh : 0 ≤ H)
    (hb : tolerance C N + 4*E + 1 ≤ B) (hw : witness N (feature N) (target N B H)) :
    ∃ w, schedule N (pairs N) E w ∧ ∀ S, loose C N S → relaxed N S → score N (2*H) w S := by
  obtain ⟨w,hp,hn,hw⟩ := hw
  obtain ⟨hc,hpos⟩ := LoadWeights.positive hp hn
  have hp' := hp none
  have hN' : (0:ℝ) < N := by linarith
  let y := cost w * (4*E) / N
  let z := w none + y
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : 0 < z := by
    unfold z y
    rcases eq_or_lt_of_le hc with h|h
    · rw [← h]
      have : 0 < w none := by linarith only [h,hpos]
      positivity
    positivity
  let x := fun i => charge N (dual w) i / z
  have hx (i : ℕ) (_ : i ∈ pairs N) : 0 ≤ x i := div_nonneg (nonneg _ _ _) hz.le
  have hzy : y * N = cost w * (4*E) := div_mul_cancel₀ _ hN'.ne'
  have hcx (i : ℕ) (hi : i ∈ pairs N) : x i * (4*E) ≤ N := by
    unfold x
    rw [div_mul_eq_mul_div,div_le_iff₀ hz]
    unfold z
    linarith only [hzy,mul_nonneg hp' hN'.le,
      mul_le_mul_of_nonneg_right (charge_le hp hc i hi) (by positivity : 0 ≤ 4*E)]
  refine ⟨_,limited he hN hx hcx,fun S hs hs' => to_score hx hs ?_⟩
  have ht := of_test hs.2.1 hs.2.2 (by unfold tolerance; positivity)
  have h₁ := profit (B:=B) (H:=H) hp hs.1 ht
  have h₂ := LoadPeak.bound hs' (dual w)
  have h₃ := diagonal_le hs' hc (prime_le hp)
  change (∑ j, w j*target N B H j) + peak N (dual w) ≤ 0 at hw
  unfold x
  rw [← sum_div,← sum_div]
  apply le_of_mul_le_mul_right _ hz
  rw [add_mul,add_mul,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  unfold z
  linarith only [hw,h₁,h₂,h₃,hzy,mul_le_mul_of_nonneg_left hb hc,
    mul_le_mul_of_nonneg_left (RateDomain.size_le hs) hy,mul_nonneg hy hh]

end
end RateRound

/-!
# Exact reduction to the sparse representation regime
-/
namespace RateExact
open Finset Filter Real GlobalRows LoadPairs LoadAlternative RateUniform RateDomain
  SemiprimeReduction SwapAveraging CharacterTransfer TwistLevels PairedAsymptotic
open scoped Classical
noncomputable section

def restricted (C : ℝ) (j N : ℕ) (K M : ℝ) : Prop :=
  ((pairs N).card:ℝ) < K*scale N →
    ∃ w, schedule N (pairs N) (err N j) w ∧
      ∀ S, loose C N S → relaxed N S → score N (M*scale N) w S

def Claim (j : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ K : ℝ, 0 < K →
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N → restricted C j N K M

def Robust (j : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 0 < K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ U ⊆ pairs N, (U = pairs N ∨ K*scale N ≤ U.card) →
      ∃ w, schedule N U (err N j) w ∧ ∀ S, loose C N S → relaxed N S → score N (M*scale N) w S

theorem bigger (j : ℕ) {C : ℝ} :
    ∃ c : ℕ, ∀ᶠ N : ℕ in atTop,
      tolerance C N + 4 * err N j + 1 ≤ 2*tolerance (c:ℝ) N := by
  obtain ⟨d,hd⟩ := exists_nat_gt C
  let b := max d j
  refine ⟨b+1,?_⟩
  filter_upwards [grow.eventually (eventually_ge_atTop 8),eventually_ge_atTop 1] with N hl hn
  have h₁ : 1 ≤ L N := by linarith
  have h₂ : 1 ≤ root N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h₃ : 1 ≤ err N b := one_le_mul_of_one_le_of_one_le h₂ (one_le_pow₀ h₁)
  have h₄ : tolerance C N ≤ err N b := by
    have he : C ≤ (b:ℝ) := hd.le.trans (Nat.cast_le.mpr (le_max_left _ _))
    unfold tolerance err root L
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ he) (Real.sqrt_nonneg _)
  have h₅ : err N j ≤ err N b := mono_err h₁ (le_max_right _ _)
  have h₆ : tolerance ((b+1:ℕ):ℝ) N = err N b * L N := by
    rw [tolerance,Real.rpow_natCast,pow_succ,← mul_assoc]
    rfl
  rw [h₆]
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_left hl (zero_le_one.trans h₃)]

theorem all_rates (h : Published) (j : ℕ) (C : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∃ w, schedule N (pairs N) (err N j) w ∧
        ∀ S, loose C N S → relaxed N S → score N (M*scale N) w S := by
  obtain ⟨c,hc⟩ := bigger (C:=C) j
  obtain ⟨M,hM,hu⟩ := GlobalExact.required h (c:ℝ) (by positivity)
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [hc,hu,parameter j,eventually_gt_atTop 0] with N hb hw hp hn
  intro he
  obtain ⟨hl,hf,hj,hN⟩ := hp
  have hE : 0 < err N j := by
    have hh : 0 < L N := by linarith
    unfold err root
    positivity
  rw [mul_assoc]
  exact RateRound.prepare hE (hj.trans hN) (by positivity) hb (hw he)

theorem required (h : Published) (j : ℕ) : Claim j := by
  intro C _ K _
  obtain ⟨M,hm,hh⟩ := all_rates h j C
  refine ⟨M,hm,?_⟩
  filter_upwards [hh] with N ht
  exact fun he _ => ht he

theorem robust {j : ℕ} (h : Claim j) : Robust j := by
  intro C hc
  obtain ⟨K,hK,h₁⟩ := many hc j
  obtain ⟨M,hM,h₂⟩ := h C hc K hK
  refine ⟨K,M,hK,hM,?_⟩
  filter_upwards [h₁,h₂,parameter j] with N hn hv ht
  intro he U hu hx
  by_cases hk : K*scale N ≤ U.card
  · obtain ⟨hp,hg⟩ := hn he U hu hk
    refine ⟨_,hp,fun S hs _ => (hg S hs).trans ?_⟩
    exact add_le_add (mul_nonneg hM.le ht.2.1.le) le_rfl
  have hu' := hx.resolve_right hk
  rw [hu'] at hk ⊢
  exact hv he (lt_of_not_ge hk)

theorem sufficient {j : ℕ} (h : Robust j) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨_,M,_,hM,hh⟩ := h C hc
  refine ⟨M,hM,?_⟩
  filter_upwards [hh] with N hn
  intro he D A hs ht
  obtain ⟨w,_,hp⟩ := hn he (pairs N) Subset.rfl (Or.inl rfl)
  have h' := conclude hp hs ht
  exact (Nat.cast_le.mpr (card_le_card (show Restorable.free N D A ⊆ D from sdiff_subset))).trans h'

theorem exact_sparse_pairs (j : ℕ) : SemiprimeReduction.Published ↔ Claim j :=
  ⟨fun h => required h j,fun h => sufficient (robust h)⟩

theorem exact_robust (j : ℕ) : SemiprimeReduction.Published ↔ Robust j :=
  ⟨fun h => robust (required h j),sufficient⟩

end
end RateExact
