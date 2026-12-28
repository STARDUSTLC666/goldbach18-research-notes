import DualGrow
import DualStop0
import DualStop1
import DualStop2
import DualStop3
import DualStop4
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem case0LBX (q : Slot) : Outcome (some (false,false,1),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,1),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),5,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LEX (q : Slot) : Outcome (some (false,false,4),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,4),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),5,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LHX (q : Slot) : Outcome (some (false,false,7),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,false,7),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),4,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case0LJ0LG : Outcome (some (false,false,9),some (false,false,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,9),some (false,false,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),7,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LJ0LH : Outcome (some (false,false,9),some (false,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (false,false,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (2*u+5) (leftBlock 8) (zero 41 [])),6,by decide,rfl,?_⟩
  exact plain 8 1 (2*u+5) 39

theorem case0LJ0LI : Outcome (some (false,false,9),some (false,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (false,false,8)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (2*u+5) (leftBlock 8) (zero 41 [])),14,by decide,rfl,?_⟩
  exact plain 8 1 (2*u+5) 39

theorem case0LJ0LK : Outcome (some (false,false,9),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,9),some (false,false,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),11,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LJ0LL : Outcome (some (false,false,9),some (false,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (false,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (2*u+4) (leftBlock 8) (zero 41 [])),15,by decide,rfl,?_⟩
  exact plain 8 2 (2*u+4) 39

theorem case0LJ0LO : Outcome (some (false,false,9),some (false,false,14)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,9),some (false,false,14)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),9,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LJ0RB : Outcome (some (false,false,9),some (false,true,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,9),some (false,true,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),9,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LJ0RE : Outcome (some (false,false,9),some (false,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (false,true,4)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),9,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LJ0RH : Outcome (some (false,false,9),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,false,9),some (false,true,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case0LJ0RL : Outcome (some (false,false,9),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (false,true,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),14,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LJ0RM : Outcome (some (false,false,9),some (false,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (false,true,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),9,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LJ0RN : Outcome (some (false,false,9),some (false,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (false,true,13)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),11,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1LC : Outcome (some (false,false,9),some (true,false,2)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (true,false,2)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (3*u+3) (leftBlock 8) (one 1 (zero 42 []))),12,by decide,rfl,?_⟩
  exact extra 8 1 (3*u+3) 38

theorem case0LJ1LG : Outcome (some (false,false,9),some (true,false,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,false,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),7,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1LH : Outcome (some (false,false,9),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (true,false,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),6,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LJ1LI : Outcome (some (false,false,9),some (true,false,8)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (true,false,8)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (3*u+6) (leftBlock 8) (zero 40 [])),5,by decide,rfl,?_⟩
  exact plain 8 1 (3*u+6) 38

theorem case0LJ1LJ : Outcome (some (false,false,9),some (true,false,9)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,false,9)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),15,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1LK : Outcome (some (false,false,9),some (true,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,false,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),13,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1LL : Outcome (some (false,false,9),some (true,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (true,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (3*u+4) (leftBlock 8) (zero 40 [])),17,by decide,rfl,?_⟩
  exact plain 8 3 (3*u+4) 38

theorem case0LJ1LM : Outcome (some (false,false,9),some (true,false,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,9),some (true,false,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),11,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LJ1RC : Outcome (some (false,false,9),some (true,true,2)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,true,2)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),13,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1RE : Outcome (some (false,false,9),some (true,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,true,4)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (2*u+5) (leftBlock 8) (zero 41 [])),8,by decide,rfl,?_⟩
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1RF : Outcome (some (false,false,9),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,true,5)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (2*u+5) (leftBlock 8) (zero 41 [])),12,by decide,rfl,?_⟩
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1RH : Outcome (some (false,false,9),some (true,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,false,9),some (true,true,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (4*u+6) (leftBlock 8) (zero 39 [])),7,by decide,rfl,?_⟩
  exact plain 8 2 (4*u+6) 37

theorem case0LJ1RL : Outcome (some (false,false,9),some (true,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (true,true,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (3*u+6) (leftBlock 8) (zero 40 [])),13,by decide,rfl,?_⟩
  exact plain 8 1 (3*u+6) 38

theorem case0LJ1RM : Outcome (some (false,false,9),some (true,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,true,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (2*u+5) (leftBlock 8) (zero 41 [])),8,by decide,rfl,?_⟩
  exact plain 8 1 (2*u+5) 39

theorem case0LJ1RN : Outcome (some (false,false,9),some (true,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,true,13)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (2*u+5) (leftBlock 8) (zero 41 [])),10,by decide,rfl,?_⟩
  exact plain 8 1 (2*u+5) 39

theorem case0LLX (q : Slot) : Outcome (some (false,false,11),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,11),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),10,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LMX (q : Slot) : Outcome (some (false,false,12),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,12),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),5,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LNX (q : Slot) : Outcome (some (false,false,13),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,13),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),7,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LQ0LE : Outcome (some (false,false,16),some (false,false,4)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,16),some (false,false,4)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),5,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LQ0LF : Outcome (some (false,false,16),some (false,false,5)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,16),some (false,false,5)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),9,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LQ0LG : Outcome (some (false,false,16),some (false,false,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,16),some (false,false,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),5,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LQ0LH : Outcome (some (false,false,16),some (false,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,16),some (false,false,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),4,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LQ0LL : Outcome (some (false,false,16),some (false,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,16),some (false,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (2*u+5) (leftBlock 8) (zero 41 [])),10,by decide,rfl,?_⟩
  exact plain 8 1 (2*u+5) 39

theorem case0LQ0LM : Outcome (some (false,false,16),some (false,false,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,16),some (false,false,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),5,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LQ0LN : Outcome (some (false,false,16),some (false,false,13)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,16),some (false,false,13)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),7,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LQ0LO : Outcome (some (false,false,16),some (false,false,14)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,16),some (false,false,14)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (1*u+4) (leftBlock 8) (zero 42 [])),9,by decide,rfl,?_⟩
  exact plain 8 1 (1*u+4) 40

theorem case0LQ0RB : Outcome (some (false,false,16),some (false,true,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,16),some (false,true,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),7,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LQ0RC : Outcome (some (false,false,16),some (false,true,2)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,false,16),some (false,true,2)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),7,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case0LQ0RH : Outcome (some (false,false,16),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,false,16),some (false,true,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),6,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case0LQ0RL : Outcome (some (false,false,16),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,false,16),some (false,true,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),12,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case0LQ0RL
