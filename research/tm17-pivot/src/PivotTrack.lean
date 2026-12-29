import PivotSeed
/-! Instances of a row generator and the actual blank trajectory.
The track abstraction is adapted from R85 NextSeed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Pivot
/-- Any finite seed with a blank right half and a proved path
to an even row. Earlier even rows require explicit decompositions. -/
structure Track where
  init : Config 17
  base : ℕ
  cost : ℕ
  west : ℕ
  launch : run machine init cost=some (view (lane base []))
  large : 6≤base ∧ 2∣base
  leftBlank : ∀ i, west≤i → init.2 (.negSucc i)=false
  rightBlank : ∀ i : ℕ, 0<i → init.2 (i:ℤ)=false
  below : ∀ n, 4≤n → Even n → n<base → Has n

def initial := seed 6
def triple : Track where
  init := initial
  base := 6
  cost := 39
  west := 9
  launch := six
  large := by decide
  leftBlank := by intro i hi;simp [initial,seed];omega
  rightBlank := by intro i hi;simp [initial,seed]
  below := by
    rintro n lo ⟨k,h⟩ hi
    exact ⟨2,2,by decide,by decide,by omega⟩

def rowAt (s : Track) (k : ℕ) := s.base+2*k

theorem stage (s : Track) {k : ℕ} (past : ∀ j<k, Has (rowAt s j)) :
    ∃ t, s.cost+k≤t ∧ run machine s.init t=some (view (lane (rowAt s k) [])) := by
  obtain ⟨t,le,h⟩ := reachLane s.large.1 s.large.2 past
  refine ⟨s.cost+t,by omega,?_⟩
  rw [run_add,s.launch]
  exact h

theorem noStop (c : Config 17) : step machine c≠none := by
  have h := total c.1 (c.2 0)
  intro dead
  unfold step at dead
  apply h
  exact Option.map_eq_none_iff.mp dead

def escape (t : ℕ) : Tape 17 := L 6 [] (zero t [true,false,true,true,true])
theorem blankRun (t : ℕ) :
    run machine (blank 3) (6+t)=some (view (escape t)) := by
  have start : Go machine 6 (vacant 3) (escape 0) := rfl
  have moreSteps : Go machine t (escape 0) (escape t) := by
    induction t with
    | zero => rfl
    | succ i ih =>
      exact ih.plus (show Go machine 1 (escape i) (escape (i+1)) from rfl)
  rw [←view_vacant]
  exact iterate_sound (start.plus moreSteps)

end TM17.Pivot
#print axioms TM17.Pivot.stage
#print axioms TM17.Pivot.blankRun
#print axioms TM17.Pivot.noStop
