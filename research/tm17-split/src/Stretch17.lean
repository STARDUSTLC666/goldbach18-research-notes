import Band17
/-! Generated short entry paths. The return on a block of arbitrary
length follows from the induction lemmas of Band17. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TM17.Split.Orbit

theorem safe1LA : Safe (some (true,false,0)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨3,13,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+6) (zero 14 []))
  exact bandHop u 7 rfl rfl
theorem safe0RB : Safe (some (false,true,1)) (signal 7 5) := by
  apply repeatBand (fun u => u%2=0) (by decide)
  intro u ev
  refine ⟨2,14,?_,by omega⟩
  refine extend ?_ (oddBand (u+4) (by omega) (zero 15 []))
  exact bandHop u 5 rfl rfl
theorem safe0RC : Safe (some (false,true,2)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨4,12,?_,by trivial⟩
  refine extend ?_ (extraBand u)
  exact bandHop u 5 rfl rfl
theorem safe1LD : Safe (some (true,false,3)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨3,13,?_,by trivial⟩
  refine extend ?_ (endBand 2 (u+5) (zero 14 []))
  exact bandHop u 6 rfl rfl
theorem safe0LE : Safe (some (false,false,4)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨1,15,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+4) (zero 16 []))
  exact bandHop u 3 rfl rfl
theorem safe1RE : Safe (some (true,true,4)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨3,13,?_,by trivial⟩
  refine extend ?_ (endBand 2 (u+5) (zero 14 []))
  exact bandHop u 4 rfl rfl
theorem safe0LF : Safe (some (false,false,5)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨1,15,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+4) (zero 16 []))
  exact bandHop u 7 rfl rfl
theorem safe1LF : Safe (some (true,false,5)) (signal 7 5) := by
  apply repeatBand (fun u => u%2=0) (by decide)
  intro u ev
  refine ⟨2,14,?_,by omega⟩
  refine extend ?_ (oddBand (u+4) (by omega) (zero 15 []))
  exact bandHop u 9 rfl rfl
theorem safe1RF : Safe (some (true,true,5)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨3,13,?_,by trivial⟩
  refine extend ?_ (endBand 2 (u+5) (zero 14 []))
  exact bandHop u 8 rfl rfl
theorem safe0LG : Safe (some (false,false,6)) (signal 7 5) := by
  apply repeatBand (fun u => u%2=0) (by decide)
  intro u ev
  refine ⟨2,14,?_,by omega⟩
  refine extend ?_ (oddBand (u+4) (by omega) (zero 15 []))
  exact bandHop u 3 rfl rfl
theorem safe0LH : Safe (some (false,false,7)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨3,13,?_,by trivial⟩
  refine extend ?_ (endBand 2 (u+5) (zero 14 []))
  exact bandHop u 2 rfl rfl
theorem safe1LH : Safe (some (true,false,7)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨4,12,?_,by trivial⟩
  refine extend ?_ (endBand 3 (u+5) (zero 13 []))
  exact bandHop u 2 rfl rfl
theorem safe0RH : Safe (some (false,true,7)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨5,11,?_,by trivial⟩
  refine extend ?_ (endBand 4 (u+5) (zero 12 []))
  exact bandHop u 4 rfl rfl
theorem safe0LL : Safe (some (false,false,11)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨2,14,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+5) (zero 15 []))
  exact bandHop u 8 rfl rfl
theorem safe0RL : Safe (some (false,true,11)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨4,12,?_,by trivial⟩
  refine extend ?_ (endBand 3 (u+5) (zero 13 []))
  exact bandHop u 10 rfl rfl
theorem safe0LM : Safe (some (false,false,12)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨1,15,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+4) (zero 16 []))
  exact bandHop u 3 rfl rfl
theorem safe1RM : Safe (some (true,true,12)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨3,13,?_,by trivial⟩
  refine extend ?_ (endBand 2 (u+5) (zero 14 []))
  exact bandHop u 4 rfl rfl
theorem safe0LN : Safe (some (false,false,13)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨1,15,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+4) (zero 16 []))
  exact bandHop u 5 rfl rfl
theorem safe1LN : Safe (some (true,false,13)) (signal 7 5) := by
  apply repeatBand (fun u => u%2=0) (by decide)
  intro u ev
  refine ⟨2,14,?_,by omega⟩
  refine extend ?_ (oddBand (u+4) (by omega) (zero 15 []))
  exact bandHop u 7 rfl rfl
theorem safe1RN : Safe (some (true,true,13)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨3,13,?_,by trivial⟩
  refine extend ?_ (endBand 2 (u+5) (zero 14 []))
  exact bandHop u 6 rfl rfl
theorem safe0LO : Safe (some (false,false,14)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨1,15,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+4) (zero 16 []))
  exact bandTwo (x := leave (some (false,false,14)) (band (u+6) (zero 17 []))) u 4 rfl rfl rfl rfl
theorem safe1LO : Safe (some (true,false,14)) (signal 7 5) := by
  apply repeatBand (fun _ => True) trivial
  intro u _
  refine ⟨2,14,?_,by trivial⟩
  refine extend ?_ (endBand 1 (u+5) (zero 15 []))
  exact bandTwo (x := leave (some (true,false,14)) (band (u+6) (zero 17 []))) u 7 rfl rfl rfl rfl

end TM17.Split.Orbit
#print axioms TM17.Split.Orbit.safe0RC
#print axioms TM17.Split.Orbit.safe0LO
#print axioms TM17.Split.Orbit.safe1LF

