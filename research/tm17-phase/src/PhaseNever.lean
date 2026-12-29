import PhaseGuard
/-! The four concrete completions never reach the missing (8,4)
configuration, even with unrestricted use of the two-sided blank tape. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 64000
namespace TM17.Phase.Guard
open Shift Four

def shadow (x : Config 17) : Bool :=
  x.1==1 && !x.2 0 && x.2 1 && x.2 (-9) && x.2 5 && !x.2 (-10)

def absent (m : Machine 17) : ℕ → Tape 17 → Bool
  | 0, _ => true
  | t+1, x => if shadow (view x) then false else
    match finiteStep m x with
    | none => false
    | some z => absent m t z

theorem sound {m : Machine 17} {x : Tape 17} {n t : ℕ}
    (h : absent m n x=true) (lt : t<n) :
    run m (view x) t ≠ some target := by
  induction n generalizing x t with
  | zero => omega
  | succ n ih =>
    rw [absent] at h
    split at h
    · contradiction
    rename_i clear
    cases t with
    | zero =>
      intro eq
      have e : view x=target := Option.some.inj eq
      rw [e] at clear
      exact clear rfl
    | succ t =>
      cases f : finiteStep m x with
      | none => rw [f] at h;contradiction
      | some z =>
        rw [f] at h
        rw [show t+1=1+t by omega,run_add,iterate_sound (show Go m 1 x z from f),Option.bind_some]
        exact ih h (by omega)

theorem short : ∀ s d, absent (table (fill s d)) (latency d) initial=true := by
  decide +kernel

theorem never (s d : Bool) (t : ℕ) :
    run (table (fill s d)) seed t ≠ some (view (point 8 4 [] [])) := by
  by_cases e : t<latency d
  · rw [←initial_eq]
    exact sound (short s d) e
  rw [show t=latency d+(t-latency d) by omega,run_add,onset,Option.bind_some]
  exact after _ _

theorem seen : ∀ s d,
    Go (table (fill s d)) (954+3*extra d) (point 3 3 [] (zero 6 [])) (point 9 3 [] []) ∧
    Go (table (fill s d)) 350 (point 9 3 [] []) exit9 := by
  unfold Go
  decide +kernel

theorem noInfiniteReturn (s d : Bool) (t : ℕ) :
    run (table (fill s d)) (view exit9) t ≠ some (view (point 8 4 [] [])) := by
  obtain ⟨g,h⟩ := seen s d
  have e := never s d (954+3*extra d+350+t)
  rw [seed_pad 6,run_add,iterate_sound (g.plus h),Option.bind_some] at e
  exact e

end TM17.Phase.Guard
#print axioms TM17.Phase.Guard.never
#print axioms TM17.Phase.Guard.noInfiniteReturn
