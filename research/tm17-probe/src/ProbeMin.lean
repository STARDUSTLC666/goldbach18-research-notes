import ProbeJoin
import ProbePart2
import ProbePart3
import ProbePart34
import ProbePart35

/-! Exact working-state threshold for the thirteen fixed instructions. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000
namespace TM17.Probe

theorem close_2 : closed 4 (put core 10 2)=true := by
  apply branch (i:=0) [0, 1, 2, 3, 21, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_2_0
  · exact close_2_1
  · exact close_2_2
  · exact close_2_3
  · exact close_2_21
  · exact close_2_32
  · exact close_2_33
  · exact close_2_34
  · exact close_2_35

theorem close_3 : closed 4 (put core 10 3)=true := by
  apply branch (i:=0) [0, 1, 2, 3, 21, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_3_0
  · exact close_3_1
  · exact close_3_2
  · exact close_3_3
  · exact close_3_21
  · exact close_3_32
  · exact close_3_33
  · exact close_3_34
  · exact close_3_35

theorem close_34 : closed 4 (put core 10 34)=true := by
  apply branch (i:=16) [0, 1, 2, 3, 21, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_34_0
  · exact close_34_1
  · exact close_34_2
  · exact close_34_3
  · exact close_34_21
  · exact close_34_32
  · exact close_34_33
  · exact close_34_34
  · exact close_34_35

theorem close_35 : closed 4 (put core 10 35)=true := by
  apply branch (i:=16) [0, 1, 2, 3, 21, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_35_0
  · exact close_35_1
  · exact close_35_2
  · exact close_35_3
  · exact close_35_21
  · exact close_35_32
  · exact close_35_33
  · exact close_35_34
  · exact close_35_35

theorem certificate : closed 5 core=true := by
  apply branch (i:=10) [2, 3, 34, 35] (by decide +kernel) (by decide +kernel)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact close_2
  · exact close_3
  · exact close_34
  · exact close_35

theorem noThree {m : Program} (h : Extends m core) : ¬Three m :=
  fun a => disprove a h certificate

theorem minimum : Classifier 10 ∧ ∀ w, Classifier w → 10≤w :=
  ⟨ten_works,fun _ => lower certificate⟩

end TM17.Probe
#print axioms TM17.Probe.certificate
#print axioms TM17.Probe.noThree
#print axioms TM17.Probe.minimum
