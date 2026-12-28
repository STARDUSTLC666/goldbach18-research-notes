import WheelEnd
set_option autoImplicit false
namespace TM17.Recover.Wheel
open Split (trial counter)

abbrev lb : Slot := some (false,false,1)
abbrev rf : Slot := some (false,true,5)

theorem growLB (n : ℕ) (h : 2≤n) (e : n%2=0) (l : Bits) :
    Run1 (table lb) (wheel n l) (wheel (n+2) l) := by
  obtain ⟨b,rfl⟩ : ∃ b, n=b+2 := ⟨n-2,by omega⟩
  have enter : Go (table lb) 2 (wheel (b+2) l) (trial 1 b l []) := rfl
  have path := enter.plus (beginTrial lb 1 b l [])
  rw [show b+2+2=1+b+3 by omega]
  exact (Run.ofGo path).trans_run1 (finish lb 1 b (by omega) l)

theorem growRF (n : ℕ) (h : 2≤n) (e : n%2=0) (l : Bits) :
    Run1 (table rf) (wheel n l) (wheel (n+4) l) := by
  obtain ⟨b,rfl⟩ : ∃ b, n=b+2 := ⟨n-2,by omega⟩
  have enter : Go (table rf) 21 (wheel (b+2) l) (counter 0 1 3 b l []) := by
    cases b <;> rfl
  rw [show b+2+4=3+b+3 by omega]
  exact (Run.ofGo enter).trans_run1 (finish rf 3 b (by omega) l)

end TM17.Recover.Wheel
#print axioms TM17.Recover.Wheel.growLB
#print axioms TM17.Recover.Wheel.growRF
