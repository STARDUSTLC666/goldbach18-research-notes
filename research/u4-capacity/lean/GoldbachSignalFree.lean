import GoldbachSignalDecode

/-!
# The even projection on primes with a nonprime complement detects exactly the restorable deletions
-/

namespace SignalFree
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection SignalProject SignalDecode Restorable
variable {N : ℕ} [NeZero N] {D A : Finset ℕ}

def pool (N : ℕ) := (points N).filter fun p => p.Prime ∧ ¬(N-p).Prime
def rest (N : ℕ) (D A : Finset ℕ) := free N D A ∩ points N

omit [NeZero N] in
theorem holds (hs : Shape N D A) : rest N D A ⊆ pool N := by
  intro p hp
  obtain ⟨hm,hn⟩ := mem_inter.mp hp
  obtain ⟨hd,hf,_⟩ := free_iff.mp hm
  exact mem_filter.mpr ⟨hn,(hs.1 p hd).1,hf⟩

omit [NeZero N] in
theorem needed (hs : Shape N D A) {p : ℕ} (hp : p ∈ pool N) (ha : N-p ∈ A) : p ∈ D := by
  obtain ⟨hx,hpr,_⟩ := mem_filter.mp hp
  have hv := (inside hx).2.1
  by_contra hd
  have hu : p ∈ original N \ D :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpr.one_lt,hv⟩,hpr⟩,hd⟩
  exact hs.2.2.2 p (mem_union_left _ hu) (N-p) (mem_union_right _ ha) (Nat.add_sub_of_le hv.le)

omit [NeZero N] in
theorem at_prime (hs : Shape N D A) {p : ℕ} (hp : p ∈ pool N) (b : Bool) :
    value N b D A p = mark (rest N D A) p +
      if b = true ∧ N-p ∈ A then 2 else 0 := by
  obtain ⟨hx,hpr,hc⟩ := mem_filter.mp hp
  have ha : p ∉ A := fun h => (hs.2.1 p h).2.2 hpr
  have hd : N-p ∉ D := fun h => hc (hs.1 _ h).1
  have hr : p ∈ rest N D A ↔ p ∈ D ∧ N-p ∉ A := by
    simp [rest,free_iff,hx,hc]
  by_cases hv : N-p ∈ A
  · have he := needed hs (mem_filter.mpr ⟨hx,hpr,hc⟩) hv
    cases b <;> norm_num [value,changeAt,mark,SignalProject.sign,ha,hd,hr,hv,he]
  simp [value,changeAt,mark,ha,hd,hr,hv]

omit [NeZero N] in
theorem even_at_prime (hs : Shape N D A) {p : ℕ} (hp : p ∈ pool N) :
    value N false D A p = mark (rest N D A) p := by
  simp [at_prime hs hp]

theorem outside (hs : Shape N D A) :
    ((free N D A).card:ℝ) ≤ (rest N D A).card + 2*log N := by
  have hu : free N D A ⊆ rest N D A ∪ SignalLift.losses N D := by
    intro p hp
    have hd := (free_iff.mp hp).1
    obtain ⟨hpr,hp'⟩ := hs.1 p hd
    by_cases hc : p.Coprime N
    · exact mem_union_left _ (mem_inter.mpr
        ⟨hp,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,by omega⟩,hc⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hd,hc⟩)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  exact hv.trans (add_le_add le_rfl (SignalLift.deleted (N:=N) le_rfl fun d hd => (hs.1 d hd).1))

def predicted (N : ℕ) [NeZero N] (b : Bool) (D A : Finset ℕ) :=
  (pool N).filter fun p =>
    |output N b D A p - N.totient| < (N.totient:ℝ)/2

theorem correct (hs : Shape N D A) (b : Bool) {p : ℕ} (hp : p ∈ pool N)
    (he : p ∉ errors N b D A) :
    p ∈ predicted N b D A ↔ p ∈ free N D A := by
  have hx := (mem_filter.mp hp).1
  have ha : |errorAt N b D A p| < (N.totient:ℝ)/2 :=
    lt_of_not_ge fun h => he (mem_filter.mpr ⟨hx,h⟩)
  rw [errorAt,at_prime hs hp b,mark] at ha
  rw [predicted,mem_filter,and_iff_right hp]
  by_cases hf : p ∈ free N D A
  · have hr : p ∈ rest N D A := mem_inter.mpr ⟨hf,hx⟩
    have hw : ¬(b = true ∧ N-p ∈ A) := fun h => (free_iff.mp hf).2.2 h.2
    rw [ite_eq_left (show p ∈ rest N D A from hr),ite_eq_right hw,add_zero,mul_one,abs_sub_comm] at ha
    exact iff_of_true ha hf
  have hr : p ∉ rest N D A := fun h => hf (mem_inter.mp h).1
  rw [ite_eq_right hr,zero_add] at ha
  refine iff_of_false ?_ hf
  intro h
  rw [abs_lt] at h
  split at ha <;> rw [abs_lt] at ha <;> linarith

end
end SignalFree
