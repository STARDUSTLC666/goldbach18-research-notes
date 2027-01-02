import GoldbachPolarMix

/-!
# Nonprincipal mass required by every separating polynomial on principal examples
-/

namespace PolarPressure
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix

def trivialAt {N : ℕ} (i : Coord N) : Prop :=
  ∃ q ∈ RootLengths.moduli N, i.val = (fun n : ℕ => (1 : DirichletCharacter ℂ q) (n : ZMod q))

def active {N : ℕ} (w : Values N) :=
  ∑ i : Coord N, if trivialAt i then 0 else ‖w i‖

variable {N : ℕ} {D A : Finset ℕ} {C T a : ℝ} {w : Values N}

theorem count (i : Coord N) (U : Finset ℕ) : ‖total U i.val‖ ≤ U.card := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s:=U) (fun k _ => PolarMix.atom_bound i k)

theorem necessary (hs : Shape N D A) (hp : FanFactor.Principal C N D A)
    (hw : Wins N D T a w) :
    (T - tolerance C N) * PolarForm.price w < 2*D.card*active w := by
  have h₀ : 0 ≤ tolerance C N := by
    unfold tolerance
    have := log_natCast_nonneg N
    positivity
  have hu (i : Coord N) :
      (conj (w i) * total D i.val).re ≤ (conj (w i) * total A i.val).re +
        (tolerance C N * ‖w i‖ + 2*D.card*(if trivialAt i then 0 else ‖w i‖)) := by
    rw [← sub_le_iff_le_add',← Complex.sub_re,← mul_sub]
    split
    · rename_i h
      obtain ⟨q,hq,he⟩ := h
      have ht : ‖total D i.val - total A i.val‖ ≤ tolerance C N := by
        rw [norm_sub_rev,he]
        exact hp q (RootLengths.valid hq).1 (RootLengths.valid hq).2
      rw [mul_zero,add_zero]
      exact PolarEdge.charge ht
    have ht : ‖total D i.val - total A i.val‖ ≤ 2*(D.card:ℝ) := by
      refine (norm_sub_le _ _).trans ((add_le_add (count i D) (count i A)).trans ?_)
      rw [hs.2.2.1,two_mul]
    exact (PolarEdge.charge ht).trans (le_add_of_nonneg_left (by positivity))
  have he := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at he
  have hh := PolarPrize.support hs (PolarDomain.split hs).2.1 (poly a w)
  have ht := (add_le_add hh le_rfl).trans_lt hw
  rw [eval_set,eval_set,← hs.2.2.1] at ht
  unfold PolarForm.price at ht ⊢
  unfold active
  linarith only [he,ht]

end
end PolarPressure
