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

theorem case0LQ1LA : Outcome (some (false,false,16),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,16),some (true,false,0)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (3*u+6) (leftBlock 8) (zero 40 [])),9,by decide,rfl,?_⟩
  exact plain 8 1 (3*u+6) 38

theorem case0LQ1LD : Outcome (some (false,false,16),some (true,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,16),some (true,false,3)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),8,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LQ1LF : Outcome (some (false,false,16),some (true,false,5)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,16),some (true,false,5)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),11,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LQ1LH : Outcome (some (false,false,16),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,false,16),some (true,false,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),4,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case0LQ1LN : Outcome (some (false,false,16),some (true,false,13)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,16),some (true,false,13)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),9,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0LQ1LQ : Outcome (some (false,false,16),some (true,false,16)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,false,16),some (true,false,16)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),11,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case0LQ1RE : Outcome (some (false,false,16),some (true,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,16),some (true,true,4)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),6,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LQ1RF : Outcome (some (false,false,16),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,16),some (true,true,5)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),10,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LQ1RM : Outcome (some (false,false,16),some (true,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,16),some (true,true,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),6,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0LQ1RN : Outcome (some (false,false,16),some (true,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,16),some (true,true,13)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),8,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case0RHX (q : Slot) : Outcome (some (false,true,7),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 6 (Path.empty (some (false,true,7),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 5 (6*u+5) (leftBlock 8) (zero 37 [])),6,by decide,rfl,?_⟩
  exact plain 8 5 (6*u+5) 35

theorem case0RLX (q : Slot) : Outcome (some (false,true,11),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,true,11),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),12,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case0RQ0LB : Outcome (some (false,true,16),some (false,false,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,true,16),some (false,false,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (2*u+4) (leftBlock 8) (zero 41 [])),7,by decide,rfl,?_⟩
  refine (lower 0 1 (2*u+4) (leftBlock 8) (zero 41 []) (by omega)).trans ?_
  exact plain 8 1 (2*u+5) 39

theorem case0RQ0LC : Outcome (some (false,true,16),some (false,false,2)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,true,16),some (false,false,2)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),7,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case0RQ0LH : Outcome (some (false,true,16),some (false,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,true,16),some (false,false,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),6,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case0RQ0LL : Outcome (some (false,true,16),some (false,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (false,true,16),some (false,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),12,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case0RQ0RC : Outcome (some (false,true,16),some (false,true,2)) none := by
  unfold Outcome
  apply sustain 3 17 35 6 precase0RQ0RC rfl
  intro u
  refine ⟨(counter 0 2 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 []))),9,by decide,rfl,?_⟩
  refine (lower 1 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  exact extra 3 1 (6*u+17) 29

theorem case0RQ0RH : Outcome (some (false,true,16),some (false,true,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 7 (Path.empty (some (false,true,16),some (false,true,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 6 (7*u+5) (leftBlock 8) (zero 36 [])),8,by decide,rfl,?_⟩
  exact plain 8 6 (7*u+5) 34

theorem case0RQ0RL : Outcome (some (false,true,16),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 6 (Path.empty (some (false,true,16),some (false,true,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 5 (6*u+5) (leftBlock 8) (zero 37 [])),14,by decide,rfl,?_⟩
  exact plain 8 5 (6*u+5) 35

theorem case0RQ1LD : Outcome (some (false,true,16),some (true,false,3)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,true,16),some (true,false,3)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),10,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case0RQ1LH : Outcome (some (false,true,16),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 6 (Path.empty (some (false,true,16),some (true,false,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 5 (6*u+5) (leftBlock 8) (zero 37 [])),6,by decide,rfl,?_⟩
  exact plain 8 5 (6*u+5) 35

theorem case0RQ1LQ : Outcome (some (false,true,16),some (true,false,16)) none := by
  unfold Outcome
  apply sustain 3 17 35 6 precase0RQ1LQ rfl
  intro u
  refine ⟨(counter 0 2 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 []))),17,by decide,rfl,?_⟩
  refine (lower 1 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  exact extra 3 1 (6*u+17) 29

theorem case0RQ1RE : Outcome (some (false,true,16),some (true,true,4)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,true,16),some (true,true,4)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),8,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case0RQ1RF : Outcome (some (false,true,16),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,true,16),some (true,true,5)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),12,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case0RQ1RM : Outcome (some (false,true,16),some (true,true,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,true,16),some (true,true,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),8,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case0RQ1RN : Outcome (some (false,true,16),some (true,true,13)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (false,true,16),some (true,true,13)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),10,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1LBX (q : Slot) : Outcome (some (true,false,1),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,1),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),5,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case1LDX (q : Slot) : Outcome (some (true,false,3),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,3),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LHX (q : Slot) : Outcome (some (true,false,7),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,false,7),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),4,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1LJX (q : Slot) : Outcome (some (true,false,9),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,false,9),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (5*u+5) (leftBlock 8) (one 1 (zero 40 []))),12,by decide,rfl,?_⟩
  exact extra 8 1 (5*u+5) 36

theorem case1LLX (q : Slot) : Outcome (some (true,false,11),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,11),q) (view f0)) rfl
  intro u
  refine ⟨(counter 1 0 2 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  refine (Run.ofGo (wrap idle 1 2 (4*u+4) (leftBlock 8) (zero 39 []))).trans ?_
  refine (lower 0 3 (4*u+4) (leftBlock 8) (zero 39 []) (by omega)).trans ?_
  exact plain 8 1 (4*u+7) 37

theorem case1LO0LG : Outcome (some (true,false,14),some (false,false,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,14),some (false,false,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LO0LK : Outcome (some (true,false,14),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,14),some (false,false,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),12,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LO0LL : Outcome (some (true,false,14),some (false,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,false,14),some (false,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),16,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1LO0LO : Outcome (some (true,false,14),some (false,false,14)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,14),some (false,false,14)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),10,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LO0RB : Outcome (some (true,false,14),some (false,true,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,14),some (false,true,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),10,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LO0RG : Outcome (some (true,false,14),some (false,true,6)) none := by
  unfold Outcome
  apply sustain 6 14 35 6 precase1LO0RG rfl
  intro u
  refine ⟨(counter 0 2 3 (6*u+13) (leftBlock 6) (zero 31 [])),10,by decide,rfl,?_⟩
  refine (lower 1 3 (6*u+13) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  exact plain 6 1 (6*u+17) 29

theorem case1LO1LC : Outcome (some (true,false,14),some (true,false,2)) none := by
  unfold Outcome
  apply sustain 3 17 35 6 precase1LO1LC rfl
  intro u
  refine ⟨(counter 0 2 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 []))),13,by decide,rfl,?_⟩
  refine (lower 1 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  exact extra 3 1 (6*u+17) 29

theorem case1LO1LL : Outcome (some (true,false,14),some (true,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 6 (Path.empty (some (true,false,14),some (true,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 5 (6*u+5) (leftBlock 8) (zero 37 [])),18,by decide,rfl,?_⟩
  exact plain 8 5 (6*u+5) 35

theorem case1LO1LM : Outcome (some (true,false,14),some (true,false,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,14),some (true,false,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),12,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LP0LG : Outcome (some (true,false,15),some (false,false,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,15),some (false,false,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),10,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LP0LK : Outcome (some (true,false,15),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,15),some (false,false,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),14,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LP0LL : Outcome (some (true,false,15),some (false,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,false,15),some (false,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),18,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1LP0LO : Outcome (some (true,false,15),some (false,false,14)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,15),some (false,false,14)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),12,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LP0RB : Outcome (some (true,false,15),some (false,true,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,15),some (false,true,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),12,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1LP0RB
