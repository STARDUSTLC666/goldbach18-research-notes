import RibbonOrbit
/-! The two input conventions use exactly one 16-state table and
one start label. Both finite samples deliberately include the odd
failure 11. No even counterexample is claimed. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace TM17.Ribbon.Auto

def mixed16 : Tape 16 := setup (stream [4,6,11,8])
def ended16 : Tape 16 := (iterate machine mixed16 2091).getD mixed16

theorem check16 :
    iterate machine mixed16 2091=some ended16 ∧ ended16.s=14 ∧ ended16.here=true ∧
    ended16.left.length=267 ∧ ended16.right=true::false::scan 4 2 (openRow []) := by
  decide +kernel

theorem exampleHalt16 : HaltAt machine (finite [4,6,11,8]) 2091 := by
  refine ⟨view ended16,iterate_sound check16.1,?_⟩
  have a : (view ended16).1=14 := check16.2.1
  have b : (view ended16).2 0=true := check16.2.2.1
  unfold step
  rw [a,b]
  rfl

theorem exampleClock :
    [clock 0,clock 1,clock 2,clock 3,clock 4,clock 5,clock 6]=
      [16,64,210,542,930,2604,3968] := by decide +kernel

theorem sameMachine :
    infiniteTape.1=0 ∧ ((∃ t, HaltAt machine infiniteTape t) ↔ ∃ n, Bad n) ∧
    (∀ t, HaltAt machine infiniteTape t → ∃ n, Bad n ∧ n≤2*t+4) ∧
    (∀ i, run machine (blank 0) (clock i)=some (point (num i))) ∧
    (∀ t, ¬HaltAt machine (blank 0) t) ∧
    (∀ t u : ℕ, t<u → run machine (blank 0) t≠run machine (blank 0) u) := by
  refine ⟨rfl,full16,?_,drive,noHalt,distinct⟩
  intro t h
  obtain ⟨k,_,b,_,_,lt⟩ := time16 h
  exact ⟨_,b,by omega⟩

end TM17.Ribbon.Auto
#print axioms TM17.Ribbon.Auto.exampleHalt16
#print axioms TM17.Ribbon.Auto.exampleClock
#print axioms TM17.Ribbon.Auto.sameMachine
