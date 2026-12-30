import GoldbachJoint

/-!
# Finite multisets of relaxed sets and the original U4 statement

PackBridge.recover realizes a swap. PackBridge.exact_packets leaves uniform exclusion open.
-/

/-!
# Integer multiplicities by minimizing the sum of squared errors over the prime pairs
-/
namespace PackSample
open Finset Real MixProfile SparseSample MixMean LoadPairs
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

theorem second {u : ι → ℝ} (hu : distribution u) (b : ι → ℝ)
    (hb : ∀ x, |b x| ≤ 1) (d : ℝ) :
    mean u (fun x => (d + (b x - mean u b))^2) ≤ d^2 + 1 := by
  let c := d - mean u b
  have h (x : ι) : (d + (b x - mean u b))^2 ≤ (c^2 + 1) + (2*c)*b x := by
    have hx := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    rw [sq_abs,one_pow] at hx
    unfold c
    linarith only [hx]
  have ht := MixMean.monotone hu h
  rw [MixMean.add,MixMean.constant hu,MixMean.scalar] at ht
  unfold c at ht
  linarith only [ht,sq_nonneg (mean u b)]

theorem next_index {u : ι → ℝ} (hu : distribution u) (f : ι → ℝ) {B : ℝ}
    (h : mean u f ≤ B) : ∃ x, f x ≤ B := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < u i := by
    by_contra! hn
    have ha := sum_nonpos (s:=univ) fun i _ => hn i
    linarith only [ha,hu.2]
  by_contra! hx
  have hv : mean u (fun _ => B) < mean u f :=
    sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hx x).le (hu.1 x))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hx i) hi⟩
  rw [MixMean.constant hu] at hv
  exact hv.not_ge h

def deviation (N : ℕ) (u : ι → ℝ) (S : ι → Finset ℕ) (t : ι → ℕ) (i : ℕ) :=
  mean (counts t) fun x => bias N (S x) i - net N u S i

theorem step (N : ℕ) {u : ι → ℝ} (hu : distribution u) (S : ι → Finset ℕ)
    (t : ι → ℕ) :
    ∃ x, ∑ i ∈ pairs N, (deviation N u S t i + (bias N (S x) i - net N u S i))^2 ≤
      (∑ i ∈ pairs N, deviation N u S t i ^ 2) + (pairs N).card := by
  apply next_index hu
  rw [MixMean.sums]
  have hx (i : ℕ) (_ : i ∈ pairs N) : ∀ x, |bias N (S x) i| ≤ 1 := by
    intro x
    unfold bias
    split_ifs <;> norm_num
  have ht := sum_le_sum (s:=pairs N) fun i hi =>
    second hu (fun x => bias N (S x) i) (hx i hi) (deviation N u S t i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht

theorem sample (N : ℕ) {u : ι → ℝ} (hu : distribution u) (S : ι → Finset ℕ) (m : ℕ) :
    ∃ t : ι → ℕ, (∑ x, t x) = m ∧
      ∑ i ∈ pairs N, deviation N u S t i ^ 2 ≤ (m:ℝ)*(pairs N).card := by
  induction m with
  | zero => exact ⟨fun _ => 0,by simp,by simp [deviation,mean,counts]⟩
  | succ m ih =>
    obtain ⟨t,ht,hh⟩ := ih
    obtain ⟨x,hx⟩ := step N hu S t
    let v := fun y => t y + if y=x then 1 else 0
    have hv (i : ℕ) : deviation N u S v i =
        deviation N u S t i + (bias N (S x) i - net N u S i) := by
      simp [deviation,mean,counts,v,add_mul,sum_add_distrib,ite_mul]
    refine ⟨v,by simp [v,sum_add_distrib,ht],?_⟩
    simp_rw [hv]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hx.trans (add_le_add hh le_rfl)

theorem total {N m : ℕ} {u : ι → ℝ} {S : ι → Finset ℕ} {t : ι → ℕ}
    (h : ∑ i ∈ pairs N, deviation N u S t i ^ 2 ≤ (m:ℝ)*(pairs N).card) :
    ∑ i ∈ pairs N, |deviation N u S t i| ≤ (pairs N).card * Real.sqrt m := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (pairs N) (fun _ => (1:ℝ))
    (fun i => |deviation N u S t i|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] at hh
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ (pairs N).card * Real.sqrt m)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [hh,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (pairs N).card)]

end
end PackSample

/-!
# No real coefficients in the witness for a failed weight search
-/
namespace PackFinite
open Finset Real MixProfile SparseSample MixMean LoadPairs MixRates MixChoice PackSample
  TwistLevels
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def length (N c : ℕ) := max 1 ⌈(((pairs N).card:ℝ) / err N c)^2⌉₊

theorem enough {N c : ℕ} (he : 0 < err N c) :
    (pairs N).card * Real.sqrt (length N c) ≤ (length N c:ℝ) * err N c := by
  have h : (((pairs N).card:ℝ) / err N c)^2 ≤ (length N c:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hx : ((pairs N).card:ℝ) ≤ Real.sqrt (length N c) * err N c :=
    (div_le_iff₀ he).mp (Real.le_sqrt_of_sq_le h)
  have hy := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (length N c))
  rw [← mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm _ ((pairs N).card:ℝ)] at hy
  exact hy

theorem estimate {N m : ℕ} {u : ι → ℝ} {S : ι → Finset ℕ} {t : ι → ℕ}
    (ht : (∑ x, t x) = m)
    (h : ∑ i ∈ pairs N, deviation N u S t i ^ 2 ≤ (m:ℝ)*(pairs N).card) :
    excess N (counts t) S ≤ (m:ℝ)*excess N u S + (pairs N).card*Real.sqrt m := by
  have hc : ∑ x, counts t x = (m:ℝ) := by unfold counts; exact_mod_cast ht
  have hi (i : ℕ) (_ : i ∈ pairs N) :
      max 0 (net N (counts t) S i) ≤ (m:ℝ)*max 0 (net N u S i) + |deviation N u S t i| := by
    have he : deviation N u S t i = net N (counts t) S i - (m:ℝ)*net N u S i := by
      rw [deviation,MixMean.sub]
      simp only [mean,← sum_mul,hc,net]
    have hh := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (net N u S i))
      (Nat.cast_nonneg (α:=ℝ) m)
    refine max_le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)) (abs_nonneg _)) ?_
    linarith only [hh,he,le_abs_self (deviation N u S t i)]
  have hh := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum] at hh
  exact hh.trans (add_le_add le_rfl (PackSample.total h))

def packet (N c : ℕ) (S : ι → Finset ℕ) : Prop :=
  ∃ t : ι → ℕ, (∑ x, t x) = length N c ∧
    excess N (counts t) S < 2*(length N c:ℝ)*err N c

theorem failed {N c : ℕ} (he : 0 < err N c) {S : ι → Finset ℕ}
    (h : ¬ table N c S) : packet N c S := by
  have hp := mt (MixRates.integer (S:=S) he) h
  obtain ⟨u,hu,hh⟩ := (strict_failure N zero_le_one S _).mp hp
  rw [one_mul,MixMean.constant hu] at hh
  obtain ⟨t,ht,hd⟩ := PackSample.sample N hu S (length N c)
  have hl : 0 < (length N c:ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  refine ⟨t,ht,?_⟩
  linarith only [estimate ht hd,enough he,mul_lt_mul_of_pos_left hh hl]

theorem normalize {N c : ℕ} {S : ι → Finset ℕ} (h : packet N c S) :
    ∃ u, distribution u ∧ excess N u S < 2*err N c := by
  obtain ⟨t,ht,hh⟩ := h
  let m : ℝ := length N c
  have hp : 0 < m := Nat.cast_pos.mpr (le_max_left 1 _)
  let u := fun i => counts t i / m
  have hu : distribution u := by
    have hc : (∑ i, counts t i) = m := by unfold counts m; exact_mod_cast ht
    exact ⟨fun i => div_nonneg (Nat.cast_nonneg _) hp.le,by
      unfold u
      rw [← Finset.sum_div,hc,div_self hp.ne']⟩
  have he (i : ℕ) : net N u S i = net N (counts t) S i / m := by
    simp only [u,net,mean,div_mul_eq_mul_div,← Finset.sum_div]
  have hx : excess N u S = excess N (counts t) S / m := by
    rw [excess,excess,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [he]
    rcases le_total 0 (net N (counts t) S i) with hi|hi
    · rw [max_eq_right hi,max_eq_right (div_nonneg hi hp.le)]
    rw [max_eq_left hi,max_eq_left (div_nonpos_of_nonpos_of_nonneg hi hp.le),zero_div]
  refine ⟨u,hu,?_⟩
  rw [hx,div_lt_iff₀ hp]
  unfold m
  linarith only [hh]

end
end PackFinite

/-!
# An integer witness turns into a true swap with an explicit loss
-/
namespace PackBridge
open Filter Finset Real MixProfile SparseSample MixMean LoadPairs MixRates MixChoice
  PackFinite MixExact MixSlots TwistLevels GlobalRepair SwapAveraging
  CharacterTransfer SemiprimeReduction LoadAlternative PairedAsymptotic
open scoped Classical
noncomputable section

def clash (N c : ℕ) (H : ℝ) := packet N c (fun i : ↥(casesAt N c H) => i.val)

theorem either {N c : ℕ} {H : ℝ} (he : 0 < err N c) :
    certified N c H ∨ clash N c H := by
  by_cases h : certified N c H
  · exact Or.inl h
  exact Or.inr (PackFinite.failed he h)

theorem recover {N c : ℕ} {H : ℝ} (hn : 4 ≤ N) (hl : 64 ≤ L N)
    (hp : 2*(original N).card + 3 < N) (h : clash N c H) :
    ∃ D A, Shape N D A ∧ Tests ((c+4:ℕ):ℝ) N D A ∧ H - err N (c+3) < D.card := by
  let S := fun i : ↥(casesAt N c H) => i.val
  obtain ⟨u,hu,hx⟩ := PackFinite.normalize h
  have hf (x : ↥(casesAt N c H)) := (mem_filter.mp x.property).2
  have hs (x) : relaxed N (S x) := (hf x).1
  have ht : compatible N (c+1) u S := by
    refine ⟨hu,fun i => (hs i).1,?_,?_⟩
    · intro f hf'
      rw [sub_le_iff_le_add]
      refine MixMean.upper hu fun x => ?_
      exact sub_le_iff_le_add.mp (((hf x).2.1 f hf').trans (mono_err (by linarith) (by omega)))
    rw [restricted hu hs]
    have h₀ : 0 ≤ err N c :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith : 0 ≤ L N) _)
    change excess N u S < 2 * err N c at hx
    linarith only [hx,step hl c,h₀]
  obtain ⟨T,hT,he,hg,_⟩ := MixExact.make hn hl hp ht
  have hb : H < mean u (fun i => gain N (S i)) := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < u i := by
      by_contra! hx
      have ha := sum_nonpos (s:=univ) fun i _ => hx i
      linarith only [ha,hu.2]
    have hv : mean u (fun _ => H) < mean u (fun x => gain N (S x)) :=
      sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x).2.2.le (hu.1 x))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hf i).2.2 hi⟩
    rwa [MixMean.constant hu] at hv
  refine ⟨_,_,hT,he,?_⟩
  exact sub_lt_iff_lt_add.mpr (hb.trans_le hg)

theorem force {N c : ℕ} {H : ℝ} (hn : 4 ≤ N) (hl : 64 ≤ L N)
    (hp : 2*(original N).card + 3 < N) (h : ¬ certified N c H) :
    clash N c H ∧ ∃ D A, Shape N D A ∧ Tests ((c+4:ℕ):ℝ) N D A ∧
      H - err N (c+3) < D.card := by
  have hr : 0 < root N := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hx : 0 < L N := by linarith
  have he : 0 < err N c := by unfold err; positivity
  have hh := (either he).resolve_left h
  exact ⟨hh,recover hn hl hp hh⟩

theorem alternative (c : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ¬ clash N c ((B+1)*scale N) ∨ large N (c+4) B := by
  filter_upwards [eventually_ge_atTop 4,grow.eventually (eventually_ge_atTop 64),
    GlobalRepair.enough,RateUniform.parameter (c+3)] with N hn hl hp ht
  by_cases h : clash N c ((B+1)*scale N)
  · obtain ⟨D,A,hs,hT,hh⟩ := recover hn hl hp h
    exact Or.inr ⟨_,_,hs,hT,by linarith only [hh,ht.2.2.1,ht.2.1]⟩
  exact Or.inl h

def Claim : Prop := ∀ c : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
  Even N → ¬ clash N c (B*scale N)

theorem exact_packets : SemiprimeReduction.Published ↔ Claim := by
  constructor
  · intro h c
    obtain ⟨B,hB,hu⟩ := LoadAlternative.upper h (c+4)
    refine ⟨B+1,by positivity,?_⟩
    filter_upwards [alternative c B,hu] with N ha hb
    exact fun he => ha.resolve_right (hb he)
  intro h
  apply MixRates.exact_cap.mpr
  intro c
  obtain ⟨B,hB,hh⟩ := h c
  refine ⟨B,hB,?_⟩
  filter_upwards [hh,grow.eventually (eventually_gt_atTop 0),
    PrimeLayer.roots.eventually (eventually_gt_atTop 0)] with N ha hl hr
  intro he
  exact (either (by unfold err; positivity)).resolve_right (ha he)

theorem refutation (c : ℕ)
    (h : ∀ B : ℝ, 0 < B → ∃ᶠ N : ℕ in atTop, Even N ∧ clash N c (B*scale N)) :
    ¬ Published := by
  intro ht
  obtain ⟨B,hB,hu⟩ := exact_packets.mp ht c
  obtain ⟨N,⟨he,hc⟩,hn⟩ := ((h B hB).and_eventually hu).exists
  exact hn he hc

end
end PackBridge
