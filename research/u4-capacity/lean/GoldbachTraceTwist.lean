import GoldbachTraceObstruction

/-!
# Testing the imbalance against every odd multiplicative twist
-/

namespace TraceTwist
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceConductors TraceTail TraceMangoldt TraceReflection

variable {N : ℕ} [NeZero N]

theorem odd_exists (hn : 2 < N) : ∃ η : DirichletCharacter ℂ N, η.Odd := by
  have h : (-1:ZMod N) ≠ 1 := by
    intro he
    have ht : ((2:ℕ) : ZMod N) = 0 := by
      have h₁ : (1:ZMod N)+1 = 0 := by calc
        _ = -1 + 1 := congrArg (· + 1) he.symm
        _ = _ := neg_add_cancel _
      simpa only [Nat.cast_ofNat,one_add_one_eq_two] using h₁
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp ht
    exact hn.not_ge (Nat.le_of_dvd (by decide : 0 < 2) hd)
  obtain ⟨χ,hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ h
  exact ⟨χ,χ.even_or_odd.resolve_left hχ⟩

omit [NeZero N] in
theorem exchange {η : DirichletCharacter ℂ N} (hη : η.Odd) (χ : DirichletCharacter ℂ N) :
    χ.Odd ↔ (χ*η).Even := by
  rw [DirichletCharacter.Even,DirichletCharacter.Odd,MulChar.mul_apply,
    show η (-1) = -1 from hη,mul_neg_one,neg_eq_iff_eq_neg]

def energy (χ : DirichletCharacter ℂ N) := ‖PsiBlock.psi N χ‖^2
def part (χ : DirichletCharacter ℂ N) := if χ ∈ high N then energy χ else 0
def difference (η χ : DirichletCharacter ℂ N) :=
  if χ.Odd then part χ - part (χ*η) else 0

theorem signed_part (hn : 1 < N) (χ : DirichletCharacter ℂ N) :
    (if χ ∈ high N then score χ else 0) =
      (if χ.Odd then part χ else 0) - (if χ.Even then part χ else 0) := by
  rw [score,signed,transform hn]
  rcases χ.even_or_odd with h|h
  · by_cases hv : χ ∈ high N <;> simp [part,h,h.not_odd,energy,hv]
  simp [part,h,h.not_even,energy]

theorem identity (hn : 1 < N) {η : DirichletCharacter ℂ N} (hη : η.Odd) :
    ∑ χ, difference η χ = bulk N := by
  let f : DirichletCharacter ℂ N → ℝ := fun χ => if χ.Even then part χ else 0
  have hv : ∑ χ : DirichletCharacter ℂ N, (if χ.Odd then part (χ*η) else 0) = ∑ χ, f χ := by
    refine Eq.trans ?_ (Fintype.sum_bijective _ (Group.mulRight_bijective η)
      (fun χ => f (χ*η)) f (fun χ => rfl))
    refine sum_congr rfl fun χ _ => ?_
    simp only [f,exchange hη]
  have hu : bulk N = ∑ χ, if χ ∈ high N then score χ else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,bulk]
  rw [hu]
  simp_rw [signed_part hn]
  have hx (χ : DirichletCharacter ℂ N) : difference η χ =
      (if χ.Odd then part χ else 0) - (if χ.Odd then part (χ*η) else 0) := by
    unfold difference
    split <;> simp
  simp_rw [hx]
  rw [sum_sub_distrib,sum_sub_distrib,hv]

theorem nonneg (χ : DirichletCharacter ℂ N) : 0 ≤ part χ := by
  unfold part energy
  split <;> positivity

end
end TraceTwist
