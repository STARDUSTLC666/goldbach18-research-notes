import WheelEnd
/-! Seven actions at Q0 reach the same counter after short fixed prefixes.
All preserve an arbitrary exterior on the left. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
namespace TM17.Recover.Wheel
open Split (counter)

theorem groupRun {q0 : Slot} {c : ℕ} (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1)
    (start : ∀ m, Go (table q0) c (wheel (m+3) l) (counter 0 1 4 m l [])) :
    Run1 (table q0) (wheel n l) (wheel (n+4) l) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  rw [show m+3+4=4+m+3 by omega]
  exact (Run.ofGo (start m)).trans_run1 (finish q0 4 m (by omega) l)

theorem group0RE (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1) :
    Run1 (table (some (false,true,4))) (wheel n l) (wheel (n+4) l) :=
  groupRun (c:=34) n l lo odd (by intro m; rfl)

theorem group0RM (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1) :
    Run1 (table (some (false,true,12))) (wheel n l) (wheel (n+4) l) :=
  groupRun (c:=34) n l lo odd (by intro m; rfl)

theorem group0RN (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1) :
    Run1 (table (some (false,true,13))) (wheel n l) (wheel (n+4) l) :=
  groupRun (c:=36) n l lo odd (by intro m; rfl)

theorem group1LG (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1) :
    Run1 (table (some (true,false,6))) (wheel n l) (wheel (n+4) l) :=
  groupRun (c:=32) n l lo odd (by intro m; rfl)

theorem group1LJ (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1) :
    Run1 (table (some (true,false,9))) (wheel n l) (wheel (n+4) l) :=
  groupRun (c:=42) n l lo odd (by intro m; rfl)

theorem group1LK (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1) :
    Run1 (table (some (true,false,10))) (wheel n l) (wheel (n+4) l) :=
  groupRun (c:=38) n l lo odd (by intro m; rfl)

theorem group1RP (n : ℕ) (l : Bits) (lo : 3≤n) (odd : n%2=1) :
    Run1 (table (some (true,true,15))) (wheel n l) (wheel (n+4) l) :=
  groupRun (c:=38) n l lo odd (by intro m; rfl)

end TM17.Recover.Wheel
#print axioms TM17.Recover.Wheel.group0RE
#print axioms TM17.Recover.Wheel.group0RM
#print axioms TM17.Recover.Wheel.group0RN
#print axioms TM17.Recover.Wheel.group1LG
#print axioms TM17.Recover.Wheel.group1LJ
#print axioms TM17.Recover.Wheel.group1LK
#print axioms TM17.Recover.Wheel.group1RP
