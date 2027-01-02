import GoldbachPolarFamily
import GoldbachPolarRound

/-!
# All available composites for a fixed deletion set
-/

namespace PolarDomain
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarFamily

def ready (N : ℕ) (D : Finset ℕ) :=
  (∀ p ∈ D, p.Prime ∧ p < N) ∧
  ∀ i ∈ original N \ D, ∀ j ∈ original N \ D, i+j ≠ N

def pool (N : ℕ) (D : Finset ℕ) :=
  (range N).filter fun i => 2 ≤ i ∧ ¬i.Prime ∧ i+i ≠ N ∧ N-i ∉ original N \ D

def Legal (N : ℕ) (U A : Finset ℕ) :=
  A ⊆ U ∧ ∀ i ∈ A, ∀ j ∈ A, i+j ≠ N

def dot (U : Finset ℕ) (x : ℕ → ℝ) (z : ℕ → ℂ) := ∑ i ∈ U, (x i:ℂ) * z i
def total (D : Finset ℕ) (z : ℕ → ℂ) := ∑ i ∈ D, z i
def Fractional (N : ℕ) (D : Finset ℕ) (T : ℝ) :=
  ∃ x, Valid N (pool N D) x ∧ weight (pool N D) x = D.card ∧
    ∀ z ∈ bank N, ‖dot (pool N D) x z - total D z‖ ≤ T

def bit (A : Finset ℕ) (i : ℕ) : ℝ := if i ∈ A then 1 else 0

variable {N : ℕ} {D A U : Finset ℕ} {C : ℝ}

theorem proper (N : ℕ) (D : Finset ℕ) : ∀ i ∈ pool N D, i+i ≠ N :=
  fun _ hi => (mem_filter.mp hi).2.2.2.1

theorem split (h : Shape N D A) : ready N D ∧ Legal N (pool N D) A := by
  have hv := h.2.2.2
  refine ⟨⟨h.1,fun i hi j hj => hv _ (mem_union_left _ hi) _ (mem_union_left _ hj)⟩,
    ?_,fun i hi j hj => hv _ (mem_union_right _ hi) _ (mem_union_right _ hj)⟩
  intro i hi
  obtain ⟨hp,ht,hn⟩ := h.2.1 i hi
  have ha : i ∈ (original N \ D) ∪ A := mem_union_right _ hi
  exact mem_filter.mpr ⟨mem_range.mpr ht,hp,hn,hv i ha i ha,
    fun he => hv i ha _ (mem_union_left _ he) (by omega)⟩

theorem assemble (hd : ready N D) (ha : Legal N (pool N D) A) (hk : A.card = D.card) :
    Shape N D A := by
  have cross (u : ℕ) (hu : u ∈ A) (v : ℕ) (hv : v ∈ original N \ D) : u+v ≠ N := by
    intro h
    apply (mem_filter.mp (ha.1 hu)).2.2.2.2
    rwa [show N-u=v by omega]
  refine ⟨hd.1,?_,hk.symm,?_⟩
  · intro i hi
    obtain ⟨he,hp,hn,_⟩ := mem_filter.mp (ha.1 hi)
    exact ⟨hp,mem_range.mp he,hn⟩
  intro S i hi j hj
  rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with e|e
  · exact hd.2 i h j e
  · rw [add_comm];exact cross j e i h
  · exact cross i h j e
  exact ha.2 i h j e

theorem legal_bit (h : Legal N U A) : Valid N U (bit A) := by
  constructor
  · intro i
    unfold bit;split <;> norm_num
  intro i _ j _ he
  unfold bit
  split <;> split <;> norm_num
  exact False.elim (h.2 i (by assumption) j (by assumption) he)

theorem bit_mass (h : A ⊆ U) : weight U (bit A) = A.card := by
  unfold weight bit
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  simp

theorem bit_dot (h : A ⊆ U) (z : ℕ → ℂ) : dot U (bit A) z = total A z := by
  simp only [dot,bit,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h,total]

theorem relax (hs : Shape N D A) (ht : Tests C N D A) :
    Fractional N D (tolerance C N) := by
  have h := (split hs).2
  refine ⟨bit A,legal_bit h,(bit_mass h.1).trans (by rw [hs.2.2.1]),?_⟩
  intro z hz
  rw [bit_dot h.1]
  obtain ⟨q,hq,χ,rfl⟩ := extract hz
  have : NeZero q := ⟨Nat.ne_of_gt (RootLengths.valid hq).1⟩
  exact ht q χ (RootLengths.valid hq).2

end
end PolarDomain
