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

theorem case1LP0RG : Outcome (some (true,false,15),some (false,true,6)) none := by
  unfold Outcome
  apply sustain 6 14 35 6 precase1LP0RG rfl
  intro u
  refine ⟨(counter 0 2 3 (6*u+13) (leftBlock 6) (zero 31 [])),12,by decide,rfl,?_⟩
  refine (lower 1 3 (6*u+13) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  exact plain 6 1 (6*u+17) 29

theorem case1LP1LC : Outcome (some (true,false,15),some (true,false,2)) none := by
  unfold Outcome
  apply sustain 3 17 35 6 precase1LP1LC rfl
  intro u
  refine ⟨(counter 0 2 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 []))),15,by decide,rfl,?_⟩
  refine (lower 1 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  exact extra 3 1 (6*u+17) 29

theorem case1LP1LL : Outcome (some (true,false,15),some (true,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 6 (Path.empty (some (true,false,15),some (true,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 5 (6*u+5) (leftBlock 8) (zero 37 [])),20,by decide,rfl,?_⟩
  exact plain 8 5 (6*u+5) 35

theorem case1LP1LM : Outcome (some (true,false,15),some (true,false,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,15),some (true,false,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),14,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LP1RO : Outcome (some (true,false,15),some (true,true,14)) none := by
  unfold Outcome
  apply sustain 6 14 35 6 precase1LP1RO rfl
  intro u
  refine ⟨(counter 0 2 3 (6*u+13) (leftBlock 6) (zero 31 [])),28,by decide,rfl,?_⟩
  refine (lower 1 3 (6*u+13) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  exact plain 6 1 (6*u+17) 29

theorem case1LQ0LC : Outcome (some (true,false,16),some (false,false,2)) none := by
  unfold Outcome
  apply sustain 3 15 37 4 precase1LQ0LC rfl
  intro u
  refine ⟨(counter 0 1 1 (4*u+12) (leftBlock 3) (one 1 (zero 37 []))),10,by decide,rfl,?_⟩
  refine (lower 0 1 (4*u+12) (leftBlock 3) (one 1 (zero 37 [])) (by omega)).trans ?_
  exact extra 3 1 (4*u+13) 33

theorem case1LQ0LE : Outcome (some (true,false,16),some (false,false,4)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,false,4)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),5,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case1LQ0LF : Outcome (some (true,false,16),some (false,false,5)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,false,5)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),9,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case1LQ0LK : Outcome (some (true,false,16),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,false,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (4*u+6) (leftBlock 8) (zero 39 [])),9,by decide,rfl,?_⟩
  exact plain 8 2 (4*u+6) 37

theorem case1LQ0LM : Outcome (some (true,false,16),some (false,false,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,false,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),5,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case1LQ0LN : Outcome (some (true,false,16),some (false,false,13)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,false,13)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 1 (4*u+4) (leftBlock 8) (one 1 (zero 41 []))),7,by decide,rfl,?_⟩
  exact extra 8 1 (4*u+4) 37

theorem case1LQ0LQ : Outcome (some (true,false,16),some (false,false,16)) none := by
  unfold Outcome
  apply sustain 3 15 37 4 precase1LQ0LQ rfl
  intro u
  refine ⟨(counter 0 1 1 (4*u+12) (leftBlock 3) (one 1 (zero 37 []))),12,by decide,rfl,?_⟩
  refine (lower 0 1 (4*u+12) (leftBlock 3) (one 1 (zero 37 [])) (by omega)).trans ?_
  exact extra 3 1 (4*u+13) 33

theorem case1LQ0RG : Outcome (some (true,false,16),some (false,true,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,true,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),6,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LQ0RK : Outcome (some (true,false,16),some (false,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,true,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),10,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LQ0RL : Outcome (some (true,false,16),some (false,true,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,false,16),some (false,true,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),14,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1LQ0RO : Outcome (some (true,false,16),some (false,true,14)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (false,true,14)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1LQ1LA : Outcome (some (true,false,16),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (true,false,0)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 1 1 (4*u+6) (leftBlock 8) (zero 39 [])),11,by decide,rfl,?_⟩
  refine (lower 0 1 (4*u+6) (leftBlock 8) (zero 39 []) (by omega)).trans ?_
  exact plain 8 1 (4*u+7) 37

theorem case1LQ1LH : Outcome (some (true,false,16),some (true,false,7)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,false,16),some (true,false,7)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),4,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1LQ1RB : Outcome (some (true,false,16),some (true,true,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (true,false,16),some (true,true,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 2 (3*u+5) (leftBlock 8) (zero 40 [])),8,by decide,rfl,?_⟩
  exact plain 8 2 (3*u+5) 38

theorem case1LQ1RF : Outcome (some (true,false,16),some (true,true,5)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,false,16),some (true,true,5)) (view f0)) rfl
  intro u
  refine ⟨(counter 1 0 2 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  refine (Run.ofGo (wrap idle 1 2 (4*u+4) (leftBlock 8) (zero 39 []))).trans ?_
  refine (lower 0 3 (4*u+4) (leftBlock 8) (zero 39 []) (by omega)).trans ?_
  exact plain 8 1 (4*u+7) 37

theorem case1REX (q : Slot) : Outcome (some (true,true,4),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,4),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),6,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RFX (q : Slot) : Outcome (some (true,true,5),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,5),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),10,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RMX (q : Slot) : Outcome (some (true,true,12),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,12),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),6,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RNX (q : Slot) : Outcome (some (true,true,13),q) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,13),q) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RP0LG : Outcome (some (true,true,15),some (false,false,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,15),some (false,false,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),12,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RP0LK : Outcome (some (true,true,15),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,15),some (false,false,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),16,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RP0LL : Outcome (some (true,true,15),some (false,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,true,15),some (false,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),20,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1RP0LO : Outcome (some (true,true,15),some (false,false,14)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,15),some (false,false,14)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),14,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RP0RB : Outcome (some (true,true,15),some (false,true,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,15),some (false,true,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),14,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RP0RG : Outcome (some (true,true,15),some (false,true,6)) none := by
  unfold Outcome
  apply sustain 6 14 35 6 precase1RP0RG rfl
  intro u
  refine ⟨(counter 0 2 3 (6*u+13) (leftBlock 6) (zero 31 [])),14,by decide,rfl,?_⟩
  refine (lower 1 3 (6*u+13) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  exact plain 6 1 (6*u+17) 29

theorem case1RP1LC : Outcome (some (true,true,15),some (true,false,2)) none := by
  unfold Outcome
  apply sustain 3 17 35 6 precase1RP1LC rfl
  intro u
  refine ⟨(counter 0 2 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 []))),17,by decide,rfl,?_⟩
  refine (lower 1 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  exact extra 3 1 (6*u+17) 29

theorem case1RP1LL : Outcome (some (true,true,15),some (true,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 6 (Path.empty (some (true,true,15),some (true,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 5 (6*u+5) (leftBlock 8) (zero 37 [])),22,by decide,rfl,?_⟩
  exact plain 8 5 (6*u+5) 35

theorem case1RP1LM : Outcome (some (true,true,15),some (true,false,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,15),some (true,false,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),16,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RP1RO : Outcome (some (true,true,15),some (true,true,14)) none := by
  unfold Outcome
  apply sustain 6 14 35 6 precase1RP1RO rfl
  intro u
  refine ⟨(counter 0 2 3 (6*u+13) (leftBlock 6) (zero 31 [])),32,by decide,rfl,?_⟩
  refine (lower 1 3 (6*u+13) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  exact plain 6 1 (6*u+17) 29

theorem case1RQ0LG : Outcome (some (true,true,16),some (false,false,6)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,16),some (false,false,6)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),6,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RQ0LK : Outcome (some (true,true,16),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,16),some (false,false,10)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),10,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RQ0LL : Outcome (some (true,true,16),some (false,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 5 (Path.empty (some (true,true,16),some (false,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 4 (5*u+5) (leftBlock 8) (zero 38 [])),14,by decide,rfl,?_⟩
  exact plain 8 4 (5*u+5) 36

theorem case1RQ0LO : Outcome (some (true,true,16),some (false,false,14)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,16),some (false,false,14)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RQ0RB : Outcome (some (true,true,16),some (false,true,1)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,16),some (false,true,1)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),8,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37

theorem case1RQ0RG : Outcome (some (true,true,16),some (false,true,6)) none := by
  unfold Outcome
  apply sustain 6 14 35 6 precase1RQ0RG rfl
  intro u
  refine ⟨(counter 0 2 3 (6*u+13) (leftBlock 6) (zero 31 [])),8,by decide,rfl,?_⟩
  refine (lower 1 3 (6*u+13) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 6) (zero 31 []) (by omega)).trans ?_
  exact plain 6 1 (6*u+17) 29

theorem case1RQ1LC : Outcome (some (true,true,16),some (true,false,2)) none := by
  unfold Outcome
  apply sustain 3 17 35 6 precase1RQ1LC rfl
  intro u
  refine ⟨(counter 0 2 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 []))),11,by decide,rfl,?_⟩
  refine (lower 1 1 (6*u+15) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  refine (lower 0 1 (6*u+16) (leftBlock 3) (one 1 (zero 33 [])) (by omega)).trans ?_
  exact extra 3 1 (6*u+17) 29

theorem case1RQ1LL : Outcome (some (true,true,16),some (true,false,11)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 6 (Path.empty (some (true,true,16),some (true,false,11)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 5 (6*u+5) (leftBlock 8) (zero 37 [])),16,by decide,rfl,?_⟩
  exact plain 8 5 (6*u+5) 35

theorem case1RQ1LM : Outcome (some (true,true,16),some (true,false,12)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 4 (Path.empty (some (true,true,16),some (true,false,12)) (view f0)) rfl
  intro u
  refine ⟨(counter 0 0 3 (4*u+5) (leftBlock 8) (zero 39 [])),10,by decide,rfl,?_⟩
  exact plain 8 3 (4*u+5) 37
end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case1RQ1LM
