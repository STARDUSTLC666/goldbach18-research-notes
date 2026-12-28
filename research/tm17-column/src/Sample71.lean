import Odd71
import Mathlib.Tactic.NormNum.Prime
/-! Same right argument throughout the entire finite obstruction.
All 27 sums are even. A direct test of the left side by a unary
machine would require at least 22 states. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 26000
namespace TM17.Column

theorem fixedPrime : Nat.Prime 31397 := by norm_num

private def factors :=
  [2,17,2,3,2,31,2,5,2,3,2,7,2,101,2,3,2,5,2,89,2,3,2,13,2,7,2,
   3,2,11,2,53,2,3,2,17,2,5,2,3,2,149,2,23,2,3,2,5,2,13,2,3,2]

theorem fixedGap : Gap 55 31397 := by
  have check : ∀ i : Fin 53, let d := factors[i.val]?.getD 0
      2 ≤ d ∧ d < 31397+(i.val+1) ∧ (31397+(i.val+1)) % d = 0 := by decide +kernel
  rintro (_|i) h u hp
  · omega
  obtain ⟨a,b,c⟩ := check ⟨i,by omega⟩
  exact (Nat.prime_def_lt'.mp hp).2 _ a b (Nat.dvd_of_mod_eq_zero c)

variable {k r p q : ℕ} {M : Machine k} {e z : Fin k} {D : ℕ → Prop}

/-- Even if "accept" merely means that some future configuration is the
merge, it agrees with primality down this entire column. -/
theorem mergeIff (v : Valid M e z) (lo : 2 ≤ p) (hi : p ≤ 55) :
    reaches M (pair e p 31397) (pair e (p+31397) 2) ↔ p.Prime := by
  apply column v lo hi fixedPrime fixedGap
  refine ⟨id,fun notUp => ?_⟩
  have moves := v.pairs p 31397 lo fixedPrime.two_le
  exact moves.2 fun both => notUp (moves.1 both)

/-- The state initializer, transition and readout may all depend on q. -/
theorem barrier (v : Valid M e z) (pr : q.Prime) (gap : Gap 55 q)
    (dec : ∀ i, i ≤ 26 → Gate M e (oddAt i) q (D i))
    (u : Unary r 26 D) : 22 ≤ r := by
  apply need u _ sep55
  intro i hi
  exact column v (by unfold oddAt;omega) (by unfold oddAt;omega) pr gap (dec i hi)

theorem witness (v : Valid M e z) (small : r ≤ 21) (u : Unary r 26 D) :
    ∃ i ≤ 26, ¬ Gate M e (oddAt i) 31397 (D i) := by
  by_contra! h
  have := barrier v fixedPrime fixedGap h u
  omega

theorem noTester (v : Valid M e z) (small : r ≤ 21) :
    ¬ Unary r 26 (fun i =>
      reaches M (pair e (oddAt i) 31397) (pair e (oddAt i+31397) 2)) := by
  intro u
  have := need u (fun _ hi => mergeIff v (by unfold oddAt;omega) (by unfold oddAt;omega)) sep55
  omega

end TM17.Column
#print axioms TM17.Column.fixedPrime
#print axioms TM17.Column.fixedGap
#print axioms TM17.Column.mergeIff
#print axioms TM17.Column.barrier
#print axioms TM17.Column.witness
#print axioms TM17.Column.noTester
