import GoldbachPolarApprox

/-!
# No false positives from a list of signed character tests
-/

namespace PolarVotes
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix PolarWalk PolarApprox

def Reject (N : ℕ) (D : Finset ℕ) (T : ℝ) (b : ℤ) (s : List (ℕ → ℝ)) :=
  reward N (pool N D) (sumAt b s) + s.length*T < ∑ i ∈ D, sumAt b s i

def Short (N : ℕ) (D : Finset ℕ) (T : ℝ) (m : ℕ) :=
  ∃ b : ℤ, ∃ s : List (ℕ → ℝ), |(b:ℝ)| ≤ 3*N*m + 1 ∧ s.length = m ∧
    (∀ f ∈ s, f ∈ atoms N) ∧ Reject N D T b s

variable {N m : ℕ} {D A : Finset ℕ} {C T : ℝ}

theorem atomic {f : ℕ → ℝ} (ht : 0 ≤ T) (hf : f ∈ atoms N)
    (h : ∀ z ∈ bank N, ‖total D z - total A z‖ ≤ T) :
    ∑ i ∈ D, f i ≤ (∑ i ∈ A, f i) + T := by
  rcases mem_insert.mp hf with h₀|h₀
  · simp [h₀,ht]
  obtain ⟨z,hz,hh⟩ := mem_biUnion.mp h₀
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans (h z hz))
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans (h z hz))
  simp only [total,Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum] at hr hi
  simp only [parts,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl <;> simp only [sum_neg_distrib] <;> linarith

theorem added (ht : 0 ≤ T) (hs : D.card = A.card)
    (h : ∀ z ∈ bank N, ‖total D z - total A z‖ ≤ T)
    (b : ℤ) (s : List (ℕ → ℝ)) (ha : ∀ f ∈ s, f ∈ atoms N) :
    ∑ i ∈ D, sumAt b s i ≤ (∑ i ∈ A, sumAt b s i) + s.length*T := by
  induction s with
  | nil => simp [sumAt,hs]
  | cons f s ih =>
    have hu := ih (fun g hg => ha _ (List.mem_cons_of_mem _ hg))
    have hv := atomic ht (ha f (List.mem_cons_self ..)) h
    have he (i : ℕ) : sumAt b (f::s) i = f i + sumAt b s i := by
      simp [sumAt]
      ring
    simp only [he,sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hu,hv]

theorem sound (hs : Shape N D A) (ht : Tests C N D A) :
    ¬Short N D (tolerance C N) m := by
  rintro ⟨b,s,_,_,ha,hw⟩
  have hp : 0 ≤ tolerance C N := by
    unfold tolerance
    have := Real.log_natCast_nonneg N
    positivity
  have hc (z : ℕ → ℂ) (hz : z ∈ bank N) :
      ‖total D z - total A z‖ ≤ tolerance C N := by
    obtain ⟨q,hq,χ,rfl⟩ := PolarFamily.extract hz
    have : NeZero q := ⟨Nat.ne_of_gt (RootLengths.valid hq).1⟩
    rw [norm_sub_rev]
    exact ht q χ (RootLengths.valid hq).2
  exact hw.not_ge ((added hp hs.2.2.1 hc b s ha).trans
    (add_le_add (PolarPrize.support hs (PolarDomain.split hs).2.1 _) le_rfl))

end
end PolarVotes
