import GoldbachPolarFine

/-!
# The compact convex body of relaxed measurements
-/

namespace PolarSpace
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain

abbrev Coord (N : ℕ) := ↥(bank N)
abbrev Values (N : ℕ) := Coord N → ℂ
abbrev Space (N : ℕ) := ℝ × Values N

def mark (N k : ℕ) : Space N := (1,fun z => z.val k)
def dataVec (N : ℕ) (A : Finset ℕ) : Space N := ∑ k ∈ A, mark N k
def measure (N : ℕ) (U : Finset ℕ) (x : ℕ → ℝ) : Space N :=
  ∑ k ∈ U, x k • mark N k

def body (N : ℕ) (D : Finset ℕ) :=
  measure N (pool N D) '' {x | Valid N (pool N D) x}
def box (N : ℕ) (D : Finset ℕ) (T : ℝ) :=
  Set.prod ({(D.card:ℝ)} : Set ℝ) (Metric.closedBall (dataVec N D).2 T)

theorem coords (N : ℕ) (U : Finset ℕ) (x : ℕ → ℝ) :
    (measure N U x).1 = weight U x ∧ ∀ z : Coord N, (measure N U x).2 z = dot U x z.val := by
  constructor
  · simp [measure,mark,weight,Prod.fst_sum]
  intro z
  simp [measure,mark,dot,Prod.snd_sum,Finset.sum_apply,Complex.real_smul]

theorem entries (N : ℕ) (D : Finset ℕ) :
    (dataVec N D).1 = D.card ∧ ∀ z : Coord N, (dataVec N D).2 z = total D z.val := by
  constructor
  · simp [dataVec,mark,Prod.fst_sum]
  intro z
  simp [dataVec,mark,total,Prod.snd_sum,Finset.sum_apply]

theorem valid_compact (N : ℕ) (U : Finset ℕ) : IsCompact {x | Valid N U x} := by
  have he : {x | Valid N U x} =
      Set.Icc (0:ℕ → ℝ) 1 ∩
      ⋂ i ∈ U, ⋂ j ∈ U, ⋂ (_ : i+j=N), {x : ℕ → ℝ | x i + x j ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq,Valid,Set.mem_inter_iff,Set.mem_Icc,Pi.le_def,Pi.zero_apply,
      Pi.one_apply,Set.mem_iInter]
    simp only [forall_and]
  rw [he]
  refine isCompact_Icc.inter_right ?_
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).add (continuous_apply j)) continuous_const

theorem compact (N : ℕ) (D : Finset ℕ) : IsCompact (body N D) := by
  exact (valid_compact N (pool N D)).image (by unfold measure;fun_prop)

theorem convex (N : ℕ) (D : Finset ℕ) : Convex ℝ (body N D) := by
  intro u hu v hv a b ha hb he
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  change Valid N (pool N D) x at hx
  change Valid N (pool N D) y at hy
  have aux (s t : ℝ) (hs : s ≤ 1) (ht : t ≤ 1) : a*s + b*t ≤ 1 :=
    (add_le_add (mul_le_of_le_one_right ha hs) (mul_le_of_le_one_right hb ht)).trans_eq he
  refine ⟨fun k => a*x k + b*y k,⟨?_,?_⟩,?_⟩
  · intro k
    exact ⟨add_nonneg (mul_nonneg ha (hx.1 k).1) (mul_nonneg hb (hy.1 k).1),
      aux _ _ (hx.1 k).2 (hy.1 k).2⟩
  · intro i hi j hj hij
    linarith only [aux _ _ (hx.2 _ hi _ hj hij) (hy.2 _ hi _ hj hij)]
  unfold measure
  simp only [smul_sum,← sum_add_distrib,smul_smul,add_smul]

theorem absent {N : ℕ} {D : Finset ℕ} {T : ℝ} (h : ¬Fractional N D T) :
    Disjoint (body N D) (box N D T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hb
  obtain ⟨hw,ht⟩ := hb
  obtain ⟨hp,hq⟩ := coords N (pool N D) x
  apply h
  refine ⟨x,hx,hp.symm.trans hw,?_⟩
  intro z hz
  let i : Coord N := ⟨z,hz⟩
  rw [← show (measure N (pool N D) x).2 i = dot (pool N D) x z from hq i,
    ← show (dataVec N D).2 i = total D z from (entries N D).2 i]
  rw [Metric.mem_closedBall,dist_eq_norm] at ht
  exact (norm_le_pi_norm _ i).trans ht

end
end PolarSpace
