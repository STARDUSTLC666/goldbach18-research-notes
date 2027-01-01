import GoldbachSignalCross

/-!
# Replace the detector by the ordinary prime character sum in either parity
-/

namespace SignalPrime
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection SignalProject SignalDecode SignalCross Restorable
variable {N : ℕ} {D A : Finset ℕ}

def primes (N : ℕ) := (points N).filter Nat.Prime

theorem inside_primes : primes N ⊆ points N := filter_subset _ _

theorem restricted (χ : DirichletCharacter ℂ N) :
    test χ (primes N) = test χ (original N) := by
  unfold test
  have h : primes N ⊆ original N := by
    intro p hp
    obtain ⟨hx,hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpr.one_lt,(inside hx).2.1⟩,hpr⟩
  refine sum_subset h fun p hp hn => MulChar.map_nonunit χ fun hu => hn ?_
  obtain ⟨hx,hpr⟩ := mem_filter.mp hp
  have hh := (mem_Ioo.mp hx).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,by omega⟩,
    (ZMod.isUnit_iff_coprime p N).mp hu⟩,hpr⟩

theorem reflected_D :
    ∑ p ∈ primes N, mark D (N-p) ≤ ((active N D A).card:ℝ) := by
  let S := (primes N).filter fun p => N-p ∈ D
  have hv (p : ℕ) (hp : p ∈ S) : p < N :=
    (inside (inside_primes (mem_filter.mp hp).1)).2.1
  have he : S.card ≤ (active N D A).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hpr,hd⟩ := mem_filter.mp (show p ∈ S from hp)
      have hl := hv p hp
      exact mem_filter.mpr ⟨hd,Or.inl (by rw [Nat.sub_sub_self hl.le]; exact (mem_filter.mp hpr).2)⟩
    intro p hp q hq hh
    have := hv p hp
    have := hv q hq
    dsimp at hh
    omega
  unfold mark
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr he

theorem reflected_A (hs : Shape N D A) :
    ∑ p ∈ primes N, mark A (N-p) ≤ ((active N D A).card:ℝ) := by
  have hi : (primes N).filter (fun p => N-p ∈ A) ⊆ active N D A := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hp).2
    have hv := (inside (inside_primes hp)).2.1
    refine mem_filter.mpr ⟨?_,Or.inr ha⟩
    by_contra hd
    have hu : p ∈ original N \ D :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpr.one_lt,hv⟩,hpr⟩,hd⟩
    exact hs.2.2.2 p (mem_union_left _ hu) (N-p) (mem_union_right _ ha) (Nat.add_sub_of_le hv.le)
  unfold mark
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card hi)

theorem direct [NeZero N] (hs : Shape N D A) :
    |(D.card:ℝ) - ∑ p ∈ primes N, changeAt D A p| ≤ 2*log N := by
  have h (p : ℕ) (hp : p ∈ primes N) : changeAt D A p = mark D p := by
    have ha : p ∉ A := fun h => (hs.2.1 p h).2.2 (mem_filter.mp hp).2
    simp [changeAt,mark,ha]
  rw [sum_congr rfl h]
  unfold mark
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,abs_of_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card inter_subset_right)))]
  have hu : D ⊆ (primes N ∩ D) ∪ SignalLift.losses N D := by
    intro p hp
    obtain ⟨hpr,hp'⟩ := hs.1 p hp
    by_cases hc : p.Coprime N
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hpr.pos,by omega⟩,hc⟩,hpr⟩,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hc⟩)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  linarith only [hv,SignalLift.deleted (N:=N) le_rfl (D:=D) fun d hd => (hs.1 d hd).1]

theorem compare [NeZero N] (hs : Shape N D A) (b : Bool) :
    |(D.card:ℝ) - ∑ p ∈ primes N, value N b D A p| ≤ 2*log N + (active N D A).card := by
  have hn (S : Finset ℕ) : 0 ≤ ∑ p ∈ primes N, mark S (N-p) :=
    sum_nonneg fun _ _ => by unfold mark; split <;> norm_num
  unfold value
  rw [sum_add_distrib,← mul_sum]
  have he : ∑ p ∈ primes N, changeAt D A (N-p) =
      (∑ p ∈ primes N, mark D (N-p)) - ∑ p ∈ primes N, mark A (N-p) := by
    unfold changeAt
    rw [sum_sub_distrib]
  rw [he]
  have h₁ := abs_le.mp (direct hs)
  have h₂ := reflected_D (N:=N) (D:=D) (A:=A)
  have h₃ := reflected_A hs
  cases b <;> simp only [SignalProject.sign,Bool.false_eq_true,ite_false,ite_true,abs_le] <;>
    constructor <;> linarith only [h₁.1,h₁.2,h₂,h₃,hn D,hn A]

end
end SignalPrime
