import GoldbachPolarFinal

/-!
# The common convex problem for all deletion sets in one size range

The coordinates are measurements of the final set, including the retained
primes. The midpoint is forbidden even before taking convex combinations.
-/

namespace RelayBody
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

def sites (N : ℕ) := (Ioo 1 N).filter fun i => i+i ≠ N
def bonus (N i : ℕ) : ℝ := if i ∈ original N then 0 else 1

def admissible (N : ℕ) (S : Finset ℕ) :=
  S ⊆ Ioo 1 N ∧ ∀ i ∈ S, ∀ j ∈ S, i+j ≠ N

-- These three bookkeeping identities follow GlobalChanges in GoldbachDual.
theorem balance {N : ℕ} {S : Finset ℕ} (he : S.card = (original N).card) :
    (original N \ S).card = (S \ original N).card := by
  have a := card_sdiff_add_card_inter (original N) S
  have b := card_sdiff_add_card_inter S (original N)
  rw [inter_comm] at a
  omega

theorem get_shape {N : ℕ} {S : Finset ℕ} (hs : admissible N S)
    (he : S.card = (original N).card) : Shape N (original N \ S) (S \ original N) := by
  refine ⟨?_,?_,balance he,?_⟩
  · intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp (Finset.mem_sdiff.mp hp).1
    exact ⟨hp,(mem_Ioo.mp hm).2⟩
  · intro a ha
    obtain ⟨hm,hp⟩ := Finset.mem_sdiff.mp ha
    exact ⟨(mem_Ioo.mp (hs.1 hm)).1,(mem_Ioo.mp (hs.1 hm)).2,
      fun h => hp (mem_filter.mpr ⟨hs.1 hm,h⟩)⟩
  have hid : (original N \ (original N \ S)) ∪ (S \ original N) = S := by
    ext i
    simp only [mem_union,Finset.mem_sdiff]
    tauto
  dsimp only
  rw [hid]
  exact hs.2

theorem recover {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) :
    ∃ S, admissible N S ∧ original N \ S = D ∧ S \ original N = A ∧
      S.card = (original N).card := by
  let S := (original N \ D) ∪ A
  have hd {i : ℕ} (h : i ∈ D) : i ∈ original N := by
    obtain ⟨hp,hl⟩ := hs.1 i h
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp.one_lt,hl⟩,hp⟩
  have ha {i : ℕ} (h : i ∈ A) : i ∉ original N :=
    fun hh => (hs.2.1 i h).2.2 (mem_filter.mp hh).2
  have h₁ : original N \ S = D := by
    ext i
    simp only [S,Finset.mem_sdiff,mem_union]
    exact ⟨fun h => Classical.byContradiction fun hh => h.2 (Or.inl ⟨h.1,hh⟩),
      fun h => ⟨hd h,fun hh => hh.elim (fun ht => ht.2 h) (fun ht => ha ht (hd h))⟩⟩
  have h₂ : S \ original N = A := by
    ext i
    simp only [S,Finset.mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hh => h.2 hh.1),fun h => ⟨Or.inr h,ha h⟩⟩
  refine ⟨S,⟨?_,hs.2.2.2⟩,h₁,h₂,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    exact mem_Ioo.mpr ⟨(hs.2.1 i h).1,(hs.2.1 i h).2.1⟩
  have a := card_sdiff_add_card_inter (original N) S
  have b := card_sdiff_add_card_inter S (original N)
  rw [inter_comm,h₁,hs.2.2.1] at a
  rw [h₂] at b
  exact b.symm.trans a

def region (N K : ℕ) (B : ℝ) (x : ℕ → ℝ) :=
  Valid N (sites N) x ∧ weight (sites N) x = (original N).card ∧
  (K:ℝ) ≤ testSum (sites N) x (bonus N) ∧ testSum (sites N) x (bonus N) ≤ B

def cloud (N K : ℕ) (B : ℝ) :=
  PolarSpace.measure N (sites N) '' {x | region N K B x}

def close (N K : ℕ) (B T : ℝ) :=
  ∃ x, region N K B x ∧ ∀ z ∈ bank N,
    ‖dot (sites N) x z - total (original N) z‖ ≤ T

def big (N K : ℕ) (T : ℝ) :=
  ∃ D A, Shape N D A ∧ K ≤ D.card ∧ ∀ z ∈ bank N, ‖total A z - total D z‖ ≤ T

variable {N K : ℕ} {B T : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}

theorem legal_sites (h : admissible N S) : Legal N (sites N) S :=
  ⟨fun _ hi => mem_filter.mpr ⟨h.1 hi,h.2 _ hi _ hi⟩,h.2⟩

theorem count (N : ℕ) (S : Finset ℕ) :
    ∑ i ∈ S, bonus N i = ((S \ original N).card:ℝ) := by
  have he : S.filter (fun i => i ∉ original N) = S \ original N := by
    ext i; simp
  rw [← he,← mul_one (((S.filter (fun i => i ∉ original N)).card):ℝ),
    ← nsmul_eq_mul,← sum_const,sum_filter]
  simp [bonus]

theorem scarce (h : region N K B x) : variance (sites N) x ≤ 2*B := by
  have he (i : ℕ) (_ : i ∈ sites N) :
      x i*(1-x i) ≤ (if i ∈ original N then 1 else 0) - x i + 2*(x i*bonus N i) := by
    by_cases hp : i ∈ original N
    · simp only [hp,bonus,ite_true]; nlinarith only [sq_nonneg (1 - x i)]
    simp only [hp,bonus,ite_false]; nlinarith only [sq_nonneg (x i)]
  have ht := sum_le_sum he
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← mul_sum] at ht
  have hc : (∑ _i ∈ (sites N).filter (fun i => i ∈ original N), (1:ℝ)) ≤ (original N).card := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card (fun _ hi => (mem_filter.mp hi).2))
  have hw := h.2.1
  have hb := h.2.2.2
  unfold variance
  unfold weight at hw
  unfold testSum at hb
  linarith only [ht,hc,hw,hb]

theorem compact (N K : ℕ) (B : ℝ) : IsCompact (cloud N K B) := by
  have hw : Continuous (weight (sites N)) := by unfold weight;fun_prop
  have he : Continuous (fun x => testSum (sites N) x (bonus N)) := by unfold testSum;fun_prop
  apply IsCompact.image _ (by unfold PolarSpace.measure;fun_prop)
  have hc : IsClosed {x | weight (sites N) x = (original N).card ∧
      (K:ℝ) ≤ testSum (sites N) x (bonus N) ∧ testSum (sites N) x (bonus N) ≤ B} := by
    exact (isClosed_eq hw (continuous_const (y:=((original N).card:ℝ)))).inter
      ((isClosed_le (continuous_const (y:=(K:ℝ))) he).inter
        (isClosed_le he (continuous_const (y:=B))))
  exact (valid_compact N (sites N)).inter_right hc

theorem convex (N K : ℕ) (B : ℝ) : Convex ℝ (cloud N K B) := by
  intro u hu v hv a b ha hb he
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  change region N K B x at hx
  change region N K B y at hy
  have aux (s t : ℝ) (hs : s ≤ 1) (ht : t ≤ 1) : a*s + b*t ≤ 1 :=
    (add_le_add (mul_le_of_le_one_right ha hs) (mul_le_of_le_one_right hb ht)).trans_eq he
  let z := fun i => a*x i + b*y i
  have hz : Valid N (sites N) z := by
    constructor
    · intro i
      exact ⟨add_nonneg (mul_nonneg ha (hx.1.1 i).1) (mul_nonneg hb (hy.1.1 i).1),
        aux _ _ (hx.1.1 i).2 (hy.1.1 i).2⟩
    intro i hi j hj hij
    unfold z
    linarith only [aux _ _ (hx.1.2 _ hi _ hj hij) (hy.1.2 _ hi _ hj hij)]
  have ht : testSum (sites N) z (bonus N) =
      a*testSum (sites N) x (bonus N) + b*testSum (sites N) y (bonus N) := by
    simp only [testSum,z,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  have hab (t : ℝ) : a*t + b*t = t := by rw [← add_mul,he,one_mul]
  refine ⟨z,⟨hz,?_,?_,?_⟩,?_⟩
  · have hw : weight (sites N) z = a*weight (sites N) x + b*weight (sites N) y := by
      simp [weight,z,mul_sum,sum_add_distrib]
    rw [hw,hx.2.1,hy.2.1,hab]
  · rw [ht]
    exact (hab _).symm.le.trans (add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha)
      (mul_le_mul_of_nonneg_left hy.2.2.1 hb))
  · rw [ht]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
      (mul_le_mul_of_nonneg_left hy.2.2.2 hb)).trans_eq (hab _)
  unfold PolarSpace.measure z
  simp only [smul_sum,← sum_add_distrib,smul_smul,add_smul]

theorem contains (hv : admissible N S) (hp : S.card = (original N).card)
    (hk : K ≤ (S \ original N).card) (hb : ((S \ original N).card:ℝ) ≤ B) :
    dataVec N S ∈ cloud N K B := by
  have hl := legal_sites hv
  have h : testSum (sites N) (bit S) (bonus N) = ((S \ original N).card:ℝ) := by
    rw [← count]
    simp only [testSum,bit,ite_mul,one_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hl.1]
  refine ⟨bit S,⟨legal_bit hl,(bit_mass hl.1).trans (by rw [hp]),
    (Nat.cast_le.mpr hk).trans_eq h.symm,h.le.trans hb⟩,?_⟩
  unfold PolarSpace.measure dataVec bit
  simp only [ite_smul,one_smul,zero_smul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hl.1]

theorem absent (h : ¬close N K B T) :
    Disjoint (cloud N K B) (box N (original N) T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hb
  have ht := hb.2
  apply h
  refine ⟨x,hx,?_⟩
  intro z hz
  let i : Coord N := ⟨z,hz⟩
  rw [← show (PolarSpace.measure N (sites N) x).2 i = dot (sites N) x z from
    (coords N (sites N) x).2 i,← show (dataVec N (original N)).2 i = total (original N) z
      from (entries N (original N)).2 i]
  rw [Metric.mem_closedBall,dist_eq_norm] at ht
  exact (norm_le_pi_norm _ i).trans ht

end
end RelayBody
