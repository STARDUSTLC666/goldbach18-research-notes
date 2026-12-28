import TrackBuild57
import TrackLimit57
import Force56
/-! Thresholds for independent, reset, read-only unary passes.
The number of passes is not a machine state count. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Tracks57
open Finset GoldbachCircleToolkit.UnarySample Port56
variable {r b : ℕ}

def best : ℕ → ℕ
  | 0 => 4
  | 1 => 24
  | 2 => 48
  | 3 => 214
  | 4 => 426
  | _ => 436

theorem exact : good r b ↔ b ≤ best r := by
  have maxed : good r (best r) ∧ ¬good r (best r + 1) := by
    by_cases h : 5 ≤ r
    · rw [show best r = 436 by unfold best; split <;> omega]
      exact ⟨extra lower5 h, upper _⟩
    interval_cases r
    · constructor
      · apply build (S:=∅) (by decide) (by decide)
        intro i j x lt y _
        change j ≤ 4 at y
        omega
      · apply exclude {(4,5)}
        · decide +kernel
        · decide +kernel
    · exact ⟨lower1,upper1⟩
    · exact ⟨lower2,upper2⟩
    · exact ⟨lower3,upper3⟩
    · exact ⟨lower4,upper4⟩
  refine ⟨fun h => ?_, mono maxed.1⟩
  by_contra! e
  exact maxed.2 (mono h e)

/-- Arbitrary queries with independently chosen transition tables. -/
def Obs (k n : ℕ) := fun f : Fin k → Fin k => f^[n]

theorem complete : Obs 7 (17-3) = Obs 7 (437-3) := by
  funext f
  exact all_functions.mpr (by decide +kernel) f

/-- A concrete reachability obstruction. Only the collision at these two
inputs is needed. The number of queries and their starting states are free. -/
theorem two_tests {f : Plug} (h : Progress f)
    (depends : ∀ i j, 4 ≤ i → 4 ≤ j → Obs 7 (i-3) = Obs 7 (j-3) →
      (grows f 2 i ↔ grows f 2 j)) :
    ¬ (RightAtTwo f 17 ∧ RightAtTwo f 437) := by
  rintro ⟨x,y⟩
  have s := depends 17 437 (by decide) (by decide) complete
  exact h.exclusive (by decide : 2 ≤ 437)
    ⟨s.mp (x.1 (by decide +kernel)), y.2 (by decide +kernel)⟩

/-- The unlimited family of transformations still fails on some arbitrarily
large inputs for each fixed finite k. -/
theorem unbounded {k : ℕ} {f : Plug} (h : Progress f)
    (depends : ∀ i j, 4 ≤ i → 4 ≤ j → Obs k (i-3) = Obs k (j-3) →
      (grows f 2 i ↔ grows f 2 j)) (L : ℕ) :
    ∃ q, L ≤ q ∧ 4 ≤ q ∧ ¬RightAtTwo f q := by
  obtain ⟨p, hp, a⟩ := Nat.exists_infinite_primes (L+k+4)
  by_cases u : RightAtTwo f p
  · let q := p+p*k.factorial
    have gt : p < q := Nat.lt_add_of_pos_right (Nat.mul_pos a.pos (Nat.factorial_pos _))
    have bad : ¬Nat.Prime q := by
      intro y
      have dv : p ∣ q := dvd_add (dvd_refl p) (dvd_mul_right p _)
      exact ((Nat.dvd_prime y).mp dv).elim a.ne_one gt.ne
    have eq : Obs k (p-3) = Obs k (q-3) := by
      funext f
      apply all_functions.mpr _ f
      intro d hd
      obtain ⟨l,t⟩ := mem_Icc.mp hd
      apply Or.inr
      refine ⟨by omega, by omega, ?_⟩
      have z : p-3 ≡ q-3 [MOD d] := by
        rw [Nat.modEq_iff_dvd' (by omega), show q-3-(p-3) = p*k.factorial by unfold q; omega]
        exact dvd_mul_of_dvd_right (Nat.dvd_factorial l t) _
      exact z
    refine ⟨q, by omega, by omega, ?_⟩
    intro w
    exact h.exclusive (q:=q) (by omega)
      ⟨(depends p q (by omega) (by omega) eq).mp (u.1 a), w.2 bad⟩
  exact ⟨p,by omega,by omega,u⟩

end Goldbach18.Tracks57
#print axioms Goldbach18.Tracks57.exact
#print axioms Goldbach18.Tracks57.two_tests
#print axioms Goldbach18.Tracks57.unbounded
