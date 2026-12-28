import BirthGrow
-- Generated trace certificates. Every transition is checked in Lean.
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
namespace TM17.Stride.Birth
open Dual (Slot counter)

theorem way0LB2 : From (some (false,false,1)) 2 none := by
  apply sustain (some (false,false,1)) 2 1
  intro u
  refine ⟨_,4,(counter 0 0 1 (1*u+0) (leftBlock 0) (zero 25 [])),rfl,rfl,?_⟩
  exact plain 0 1 (1*u+0) 23

theorem way1LB2 : From (some (true,false,1)) 2 none := by
  apply sustain (some (true,false,1)) 2 4
  intro u
  refine ⟨_,4,(counter 0 0 1 (4*u+0) (leftBlock 0) (true::zero 24 [])),rfl,rfl,?_⟩
  exact extra 0 1 (4*u+0) 20

theorem way1LD1 : From (some (true,false,3)) 1 none := by
  apply sustain (some (true,false,3)) 1 4
  intro u
  refine ⟨_,7,(counter 0 0 3 (4*u+0) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+0) 20

theorem way1LD2 : From (some (true,false,3)) 2 none := by
  apply sustain (some (true,false,3)) 2 4
  intro u
  refine ⟨_,7,(counter 0 0 3 (4*u+1) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+1) 20

theorem way0LE2 : From (some (false,false,4)) 2 none := by
  apply sustain (some (false,false,4)) 2 2
  intro u
  refine ⟨_,4,(counter 0 1 1 (2*u+0) (leftBlock 0) (zero 24 [])),rfl,rfl,?_⟩
  refine (lower 0 1 (2*u+0) (leftBlock 0) (zero 24 []) (by omega)).trans ?_
  exact plain 0 1 (2*u+1) 22

theorem way1RE1 : From (some (true,true,4)) 1 none := by
  apply sustain (some (true,true,4)) 1 4
  intro u
  refine ⟨_,5,(counter 0 0 3 (4*u+0) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+0) 20

theorem way1RE2 : From (some (true,true,4)) 2 none := by
  apply sustain (some (true,true,4)) 2 4
  intro u
  refine ⟨_,5,(counter 0 0 3 (4*u+1) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+1) 20

theorem way1RF1 : From (some (true,true,5)) 1 none := by
  apply sustain (some (true,true,5)) 1 4
  intro u
  refine ⟨_,9,(counter 0 0 3 (4*u+0) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+0) 20

theorem way1RF2 : From (some (true,true,5)) 2 none := by
  apply sustain (some (true,true,5)) 2 4
  intro u
  refine ⟨_,9,(counter 0 0 3 (4*u+1) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+1) 20

theorem way0LH1 : From (some (false,false,7)) 1 none := by
  apply sustain (some (false,false,7)) 1 4
  intro u
  refine ⟨_,3,(counter 0 0 3 (4*u+0) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+0) 20

theorem way0LH2 : From (some (false,false,7)) 2 none := by
  apply sustain (some (false,false,7)) 2 4
  intro u
  refine ⟨_,3,(counter 0 0 3 (4*u+1) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+1) 20

theorem way1LH1 : From (some (true,false,7)) 1 none := by
  apply sustain (some (true,false,7)) 1 5
  intro u
  refine ⟨_,3,(counter 0 0 4 (5*u+0) (leftBlock 0) (zero 21 [])),rfl,rfl,?_⟩
  exact plain 0 4 (5*u+0) 19

theorem way1LH2 : From (some (true,false,7)) 2 none := by
  apply sustain (some (true,false,7)) 2 5
  intro u
  refine ⟨_,3,(counter 0 0 4 (5*u+1) (leftBlock 0) (zero 21 [])),rfl,rfl,?_⟩
  exact plain 0 4 (5*u+1) 19

theorem way0RH1 : From (some (false,true,7)) 1 none := by
  apply sustain (some (false,true,7)) 1 6
  intro u
  refine ⟨_,5,(counter 0 0 5 (6*u+0) (leftBlock 0) (zero 20 [])),rfl,rfl,?_⟩
  exact plain 0 5 (6*u+0) 18

theorem way0RH2 : From (some (false,true,7)) 2 none := by
  apply sustain (some (false,true,7)) 2 6
  intro u
  refine ⟨_,5,(counter 0 0 5 (6*u+1) (leftBlock 0) (zero 20 [])),rfl,rfl,?_⟩
  exact plain 0 5 (6*u+1) 18

theorem way0LL1 : From (some (false,false,11)) 1 none := by
  apply sustain (some (false,false,11)) 1 3
  intro u
  refine ⟨_,9,(counter 0 0 2 (3*u+0) (leftBlock 0) (zero 23 [])),rfl,rfl,?_⟩
  exact plain 0 2 (3*u+0) 21

theorem way0LL2 : From (some (false,false,11)) 2 none := by
  apply sustain (some (false,false,11)) 2 3
  intro u
  refine ⟨_,9,(counter 0 0 2 (3*u+1) (leftBlock 0) (zero 23 [])),rfl,rfl,?_⟩
  exact plain 0 2 (3*u+1) 21

theorem way1LL2 : From (some (true,false,11)) 2 none := by
  apply sustain (some (true,false,11)) 2 4
  intro u
  refine ⟨_,7,(counter 1 0 2 (4*u+1) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  refine (Run.ofGo (wrap none 1 2 (4*u+0) (leftBlock 0) (zero 22 []))).trans ?_
  refine (lower 0 3 (4*u+0) (leftBlock 0) (zero 22 []) (by omega)).trans ?_
  exact plain 0 1 (4*u+3) 20

theorem way0RL1 : From (some (false,true,11)) 1 none := by
  apply sustain (some (false,true,11)) 1 5
  intro u
  refine ⟨_,11,(counter 0 0 4 (5*u+0) (leftBlock 0) (zero 21 [])),rfl,rfl,?_⟩
  exact plain 0 4 (5*u+0) 19

theorem way0RL2 : From (some (false,true,11)) 2 none := by
  apply sustain (some (false,true,11)) 2 5
  intro u
  refine ⟨_,11,(counter 0 0 4 (5*u+1) (leftBlock 0) (zero 21 [])),rfl,rfl,?_⟩
  exact plain 0 4 (5*u+1) 19

theorem way0LM2 : From (some (false,false,12)) 2 none := by
  apply sustain (some (false,false,12)) 2 2
  intro u
  refine ⟨_,4,(counter 0 1 1 (2*u+0) (leftBlock 0) (zero 24 [])),rfl,rfl,?_⟩
  refine (lower 0 1 (2*u+0) (leftBlock 0) (zero 24 []) (by omega)).trans ?_
  exact plain 0 1 (2*u+1) 22

theorem way1RM1 : From (some (true,true,12)) 1 none := by
  apply sustain (some (true,true,12)) 1 4
  intro u
  refine ⟨_,5,(counter 0 0 3 (4*u+0) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+0) 20

theorem way1RM2 : From (some (true,true,12)) 2 none := by
  apply sustain (some (true,true,12)) 2 4
  intro u
  refine ⟨_,5,(counter 0 0 3 (4*u+1) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+1) 20

theorem way0LN2 : From (some (false,false,13)) 2 none := by
  apply sustain (some (false,false,13)) 2 2
  intro u
  refine ⟨_,6,(counter 0 1 1 (2*u+0) (leftBlock 0) (zero 24 [])),rfl,rfl,?_⟩
  refine (lower 0 1 (2*u+0) (leftBlock 0) (zero 24 []) (by omega)).trans ?_
  exact plain 0 1 (2*u+1) 22

theorem way1RN1 : From (some (true,true,13)) 1 none := by
  apply sustain (some (true,true,13)) 1 4
  intro u
  refine ⟨_,7,(counter 0 0 3 (4*u+0) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+0) 20

theorem way1RN2 : From (some (true,true,13)) 2 none := by
  apply sustain (some (true,true,13)) 2 4
  intro u
  refine ⟨_,7,(counter 0 0 3 (4*u+1) (leftBlock 0) (zero 22 [])),rfl,rfl,?_⟩
  exact plain 0 3 (4*u+1) 20


end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.way1RN2
