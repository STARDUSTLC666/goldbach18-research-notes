import OrbitLine
/-! Two finite inputs for a single 17-state transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096
namespace TM17.Orbit17

def seed : Bool → Tape 17
  | false => R 0 [false,false,true,false,true,false,false,false,false] (zero 8 [])
  | true => R 0 [false,false,false,true,false,false,true,false,false,false,false] (zero 8 [])

def base (b : Bool) := if b then 10 else 8
def startup (b : Bool) := if b then 221 else 101
def initial (b : Bool) : Config 17 := (0, fun i =>
  if b then decide (i= -7 ∨ i= -4) else decide (i= -5 ∨ i= -3))

theorem input (b : Bool) : view (seed b)=initial b := by
  refine Prod.ext (by cases b <;> rfl) ?_
  funext i
  cases i with
  | ofNat j =>
    cases j with
    | zero => cases b <;> rfl
    | succ j =>
      have h := allZero_zero 7 allZero_nil j
      cases b <;> exact h
  | negSucc j =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases b <;> rfl
    | j+11 =>
      change ((seed b).left[j+11]?).getD false=_
      rw [List.getElem?_eq_none (by cases b <;> simp [seed, R])]
      cases b <;> rfl

theorem seedSteps (b : Bool) :
    Go machine (startup b) (seed b) (lane (base b) []) := by
  cases b <;> unfold Go <;> decide +kernel

theorem boot (b : Bool) :
    run machine (initial b) (startup b)=some (view (lane (base b) [])) := by
  rw [←input]
  exact iterate_sound (seedSteps b)

theorem large (b : Bool) : 6≤base b ∧ 2∣base b := by cases b <;> decide

def rowAt (b : Bool) (j : ℕ) := base b+4*j

theorem stage (b : Bool) {k : ℕ} (past : ∀ j<k, Has (rowAt b j)) :
    ∃ t, startup b+k≤t ∧
      run machine (initial b) t=some (view (lane (rowAt b k) [])) := by
  obtain ⟨t,le,h⟩ := reachLane (large b).1 (large b).2 past
  refine ⟨startup b+t,by omega,?_⟩
  rw [run_add,boot]
  exact h


theorem blankRun : run machine (blank 0) 12=run machine (blank 0) 14 := by
  let f : Tape 17 := R 12 [] [false,false,false,true,true,true]
  have a : Go machine 12 (vacant 0) f := by unfold Go;decide +kernel
  have c : Go machine 14 (vacant 0) f := by unfold Go;decide +kernel
  rw [← view_vacant,iterate_sound a,iterate_sound c]

theorem noStop (c : Config 17) : step machine c≠none := by
  have h := total c.1 (c.2 0)
  intro dead
  unfold step at dead
  apply h
  exact Option.map_eq_none_iff.mp dead


end TM17.Orbit17
#print axioms TM17.Orbit17.input
#print axioms TM17.Orbit17.boot
#print axioms TM17.Orbit17.stage
#print axioms TM17.Orbit17.blankRun
#print axioms TM17.Orbit17.noStop
