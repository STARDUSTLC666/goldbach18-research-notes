import PortExact
/-! Both probes matter. Preserve the same 19 equations
and keep genuine halting on input 4. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace TM16.Port
open ZeroStart TM16.Nine

def wire (early : Bool) : Rules T
  | 6, false => if early then none else some (false,true,9)
  | 9, false => if early then some (false,true,1) else none
  | q, b => separate color 1 q b

theorem constraints (early : Bool) : Bare (wire early) full color := by
  cases early <;> constructor <;> rfl

def haltAt (early : Bool) (n t : ℕ) :=
  Stops (tick (wire early)) (probe full color n [] []) t

theorem omitTwo : haltAt true 2 7 ∧ ¬ haltAt true 3 18 ∧ haltAt true 4 30 := by
  refine ⟨⟨_,rfl,rfl⟩,?_,⟨_,rfl,rfl⟩⟩
  rintro ⟨z,hz,hs⟩
  rw [three (constraints true)] at hz
  rw [← Option.some.inj hz] at hs
  cases hs

theorem omitThree : ¬ haltAt false 2 7 ∧ haltAt false 3 18 ∧ haltAt false 4 31 := by
  refine ⟨?_,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩
  rintro ⟨z,hz,hs⟩
  rw [two (constraints false)] at hz
  rw [← Option.some.inj hz] at hs
  cases hs

end TM16.Port
#print axioms TM16.Port.constraints
#print axioms TM16.Port.omitTwo
#print axioms TM16.Port.omitThree
