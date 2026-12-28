import BootExact62
/-! The new table has the same admissible macro decisions as R57.
Adapt the unbounded-growth argument of BootOrbit57. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Port56.Wipe62
open Wheel57 (sieve)
theorem climb (p : ℕ) (hp : 2 ≤ p) (e : p%2=0) :
    reaches tm (pair 14 p 2) (pair 14 (p+2) 2) := by
  apply seek p 2 hp le_rfl
  by_cases h : p=2
  · exact ⟨2,le_rfl,h.ge,.inl rfl,by rw [h];decide⟩
  by_cases t : sieve (p+2-3)
  · exact ⟨3,by decide,by omega,.inr (.inl rfl),t⟩
  refine ⟨5,by decide,?_,by decide,?_⟩ <;> unfold sieve at * <;> omega

theorem fromBlank (n : ℕ) : reaches tm (blank 5) (pair 14 (2+2*n) 2) := by
  induction n with
  | zero => exact ⟨34,by decide,boots⟩
  | succ n ih =>
    rw [show 2+2*(n+1)=2+2*n+2 by omega]
    exact ih.trans (climb _ (by omega) (by omega))

lemma late {n t : ℕ} (g : run tm (blank 5) t=some (pair 14 (2+2*n) 2)) : n<t := by
  by_contra! h
  have a := Twin33.growth g 0 le_rfl (fun _ _ => rfl) _ (by omega : (0:ℤ)+t < ↑(2+2*n)+2+2)
  exact Bool.false_ne_true (a.symm.trans (Seed54.end_pair _ _ _).1)

theorem forever (n : ℕ) : run tm (blank 5) n ≠ none := by
  obtain ⟨t,_,g⟩ := fromBlank n
  have := late g
  intro u
  rw [show t=n+(t-n) by omega,run_add,u] at g
  contradiction

theorem unique : Function.Injective (run tm (blank 5)) := by
  classical
  have aux (i j : ℕ) (lt : i<j) (eq : run tm (blank 5) i=run tm (blank 5) j) : False := by
    obtain ⟨t,_,g⟩ := fromBlank j
    have hit : ∃ n, run tm (blank 5) n=some (pair 14 (2+2*j) 2) := ⟨t,g⟩
    have h := Nat.find_spec hit
    have := late h
    obtain ⟨d,u⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ Nat.find hit)
    rw [u,run_add,←eq,← run_add] at h
    have := Nat.find_min' hit h
    omega
  intro i j e
  exact le_antisymm (le_of_not_gt (fun t => aux _ _ t e.symm)) (le_of_not_gt (fun t => aux _ _ t e))

theorem onOrbit (i : ℕ) :
    ¬(25+30*i).Prime ∧ reaches tm (blank 5) (pair 14 (25+30*i) 3) ∧
    ¬drops rows (25+30*i) 3 := by
  have startAt := fromBlank (12+15*i)
  rw [show 2+2*(12+15*i)=26+30*i by omega] at startAt
  have p : drops rows (26+30*i) 2 :=
    (exactDrop (by omega) le_rfl).mpr (by unfold sieve;omega)
  unfold drops at p
  rw [show 26+30*i-1=25+30*i by omega] at p
  refine ⟨(Wheel57.onOrbit i).1,startAt.trans p,?_⟩
  exact (exactDrop (by omega) (by decide)).not.mpr (by unfold sieve;omega)
end Goldbach18.Port56.Wipe62
#print axioms Goldbach18.Port56.Wipe62.fromBlank
#print axioms Goldbach18.Port56.Wipe62.forever
#print axioms Goldbach18.Port56.Wipe62.unique
#print axioms Goldbach18.Port56.Wipe62.onOrbit
