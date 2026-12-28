import BootWheel60
/-! Exact minimum number of marked cells needed by this table for startup. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 18000000
namespace Goldbach18.Compact60

def two := R (5 : Fin 17) [false,false,true,false,false] [false,true,false,false,false]

theorem twoSeed : run tm (view two) 29=some (pair 14 2 2) := by
  have h : Go tm 29 two (pairTape 14 2 2 [false] []) := rfl
  have t := iterate_sound h
  rwa [view_pairTape (allZero_cons allZero_nil) allZero_nil] at t

private theorem failure {x : Tape 17} {n : ℕ} (h : iterate tm x n=none) :
    run tm (view x) n=none := by
  cases n with
  | zero => contradiction
  | succ n =>
    change (iterate tm x n).bind (finiteStep tm) = none at h
    change (run tm (view x) n).bind (step tm) = none
    cases y : iterate tm x n with
    | none => rw [failure y]; rfl
    | some u =>
      rw [y] at h
      rw [iterate_sound y]
      change finiteStep tm u = none at h
      change step tm (view u) = none
      unfold finiteStep at h
      unfold step
      change ((if u.here then (tm u.s).2 else (tm u.s).1).map _) = none
      cases z : (if u.here then (tm u.s).2 else (tm u.s).1)
      · rfl
      rw [z] at h
      contradiction
termination_by n

def single (s : Fin 17) : ℤ → Tape 17
  | .ofNat n => R s [] (zero n [true])
  | .negSucc n => R s (zero n [true]) []

theorem blankStops (s : Fin 17) : run tm (blank s) 16=none := by
  rw [← view_vacant]
  apply failure
  fin_cases s <;> rfl

theorem singleStops (s : Fin 17) (z : ℤ) : run tm (view (single s z)) 29=none := by
  apply failure
  cases z with
  | ofNat n =>
    match n with
    | 0 | 1 | 2 | 3 | _+4 => fin_cases s <;> rfl
  | negSucc n =>
    match n with
    | 0 | 1 | 2 | _+3 => fin_cases s <;> rfl

private theorem notStarted {x : Config 17} {n : ℕ} (lo : n≤36) (h : run tm x n=none) :
    ¬reaches tm x (pair 14 2 2) := by
  rintro ⟨t,_,b⟩
  have a : Go tm 36 (pairTape 14 2 2 [false] [false,false])
      (pairTape 14 4 2 [false] []) := rfl
  have c := iterate_sound a
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at c
  have u : run tm x (t+36)=some (pair 14 4 2) := by rw [run_add,b]; exact c
  rw [show t+36=n+(t+36-n) by omega,run_add,h] at u
  contradiction

theorem noBlank (s : Fin 17) : ¬reaches tm (blank s) (pair 14 2 2) :=
  notStarted (by decide) (blankStops s)

theorem noSingle (s : Fin 17) (z : ℤ) :
    ¬reaches tm (view (single s z)) (pair 14 2 2) :=
  notStarted (by decide) (singleStops s z)

end Goldbach18.Compact60
#print axioms Goldbach18.Compact60.twoSeed
#print axioms Goldbach18.Compact60.noBlank
#print axioms Goldbach18.Compact60.noSingle
