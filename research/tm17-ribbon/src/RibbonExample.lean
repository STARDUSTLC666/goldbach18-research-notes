import RibbonSpec
/-! An intentional odd test. No suffix data beyond the seventh cell
of the header for 8 has been visited when 11 fails. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace TM17.Ribbon

def mixed : Tape 14 := pre 2 [] (stream [4,6,11,8])
def ended : Tape 14 := (iterate table mixed 2087).getD mixed

theorem exampleCheck :
    iterate table mixed 2087=some ended ∧ ended.s=2 ∧ ended.here=false ∧
    ended.left.length=263 ∧
    ended.right=true::true::false::scan 4 2 (openRow []) := by
  decide +kernel

theorem exampleHalt : HaltAt normalized (seed [4,6,11,8]) 2087 := by
  apply (liftHalt swap swap undo (input [4,6,11,8]) 2087).mpr
  refine ⟨view ended,iterate_sound exampleCheck.1,?_⟩
  have a : (view ended).1=2 := exampleCheck.2.1
  have b : (view ended).2 0=false := exampleCheck.2.2.1
  unfold step
  rw [a,b]
  rfl

theorem exampleTime (t : ℕ) : HaltAt normalized (seed [4,6,11,8]) t ↔ t=2087 := by
  have absent (k u : ℕ) (h : k≤u) (a : run normalized (seed [4,6,11,8]) k=none) :
      run normalized (seed [4,6,11,8]) u=none := by
    rw [show u=k+(u-k) by omega,run_add,a];rfl
  constructor
  · intro h
    obtain ⟨x,y⟩ := (haltStep _ _ _).mp h
    obtain ⟨u,v⟩ := (haltStep _ _ _).mp exampleHalt
    rcases lt_trichotomy t 2087 with lt|eq|gt
    · exact (u (absent _ _ lt y)).elim
    · exact eq
    exact (x (absent _ _ gt v)).elim
  rintro rfl
  exact exampleHalt

end TM17.Ribbon
#print axioms TM17.Ribbon.exampleCheck
#print axioms TM17.Ribbon.exampleTime
