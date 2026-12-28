import BirthTools
-- Generated trace certificates. Every transition is checked in Lean.
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
namespace TM17.Stride.Birth
open Dual (Slot counter)

theorem waystop0 : From none 0 (some 0) := by
  unfold From seed
  exact (cert none 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl).stop rfl rfl

theorem way0LA1 : From (some (false,false,0)) 1 none := by
  unfold From seed
  exact pump 0 false (fun w => (zero 1 w)) (one 1 (zero 7 [])) 25 5 1
    (fun w => (one 2 (zero 1 w))) (cert (some (false,false,0)) 1 (block 0 1 24) (R 0 (zero 1 (one 1 (zero 7 []))) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RA0 : From (some (false,true,0)) 0 none := by
  unfold From seed
  exact pump 0 false (fun w => (zero 1 w)) (zero 9 []) 23 5 0
    (fun w => (zero 2 (one 2 (zero 1 w)))) (cert (some (false,true,0)) 1 (block 0 0 24) (R 0 (zero 10 []) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RA0 : From (some (true,true,0)) 0 none := by
  unfold From seed
  exact pump 0 false (fun w => (one 1 (zero 1 w))) (zero 8 []) 23 5 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,true,0)) 1 (block 0 0 24) (R 0 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LB1 : From (some (false,false,1)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,1)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 29 [])) rfl).lift (leftForever 7 true 6 (zero 28 []) rfl (fun _ => rfl))

theorem way0RB1 : From (some (false,true,1)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,1)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 2 (zero 25 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 2 (zero 25 []))) rfl (fun _ => rfl))

theorem way0LC1 : From (some (false,false,2)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,2)) 8 (block 0 1 24) (R 6 (zero 8 []) (zero 27 [])) rfl).lift (leftForever 6 true 8 (zero 26 []) rfl (fun _ => rfl))

theorem way1LC1 : From (some (true,false,2)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,2)) 9 (block 0 1 24) (R 6 (zero 9 []) (zero 26 [])) rfl).lift (leftForever 6 true 9 (zero 25 []) rfl (fun _ => rfl))

theorem way0RC2 : From (some (false,true,2)) 2 (some 15) := by
  unfold From seed
  exact (cert (some (false,true,2)) 15 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way0LD0 : From (some (false,false,3)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (zero 6 []) 24 3 0
    (fun w => (zero 1 w)) (cert (some (false,false,3)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LD0 : From (some (true,false,3)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,3)) 5 (block 0 0 24) (R 7 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 7 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way0RD2 : From (some (false,true,3)) 2 none := by
  unfold From seed
  exact pump 3 false (fun w => (zero 1 w)) (zero 2 (one 2 (zero 7 []))) 23 3 0
    (fun w => (zero 3 w)) (cert (some (false,true,3)) 1 (block 0 2 24) (R 3 (zero 3 (one 2 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RD2 : From (some (true,true,3)) 2 none := by
  unfold From seed
  exact pump 3 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 2 (zero 7 []))) 23 3 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,3)) 1 (block 0 2 24) (R 3 (one 1 (zero 2 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LE0 : From (some (true,false,4)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,4)) 2 (block 0 0 24) (R 6 (zero 7 []) (zero 2 (one 1 (zero 24 [])))) rfl).lift (leftForever 6 true 7 (zero 1 (one 1 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RE0 : From (some (false,true,4)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,4)) 2 (block 0 0 24) (R 6 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way0RE2 : From (some (false,true,4)) 2 (some 630) := by
  unfold From seed
  exact (cert (some (false,true,4)) 630 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl

theorem way1RG0 : From (some (true,true,6)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,6)) 3 (block 0 0 24) (R 7 (zero 8 []) (zero 2 (one 1 (zero 23 [])))) rfl).lift (leftForever 7 true 8 (zero 1 (one 1 (zero 23 []))) rfl (fun _ => rfl))

theorem way1RG1 : From (some (true,true,6)) 1 none := by
  unfold From seed
  exact (cert (some (true,true,6)) 1070 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 15 (zero 12 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 15 (zero 12 []))) rfl (fun _ => rfl))

theorem way1RN0 : From (some (true,true,13)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,13)) 5 (block 0 0 24) (R 7 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 7 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way0LO1 : From (some (false,false,14)) 1 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (zero 6 []) 24 2 0
    (fun w => w) (cert (some (false,false,14)) 0 (block 0 1 24) (R 9 (zero 2 (one 1 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LO0 : From (some (true,false,14)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,14)) 8 (block 0 0 24) (R 6 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way1LO2 : From (some (true,false,14)) 2 (some 642) := by
  unfold From seed
  exact (cert (some (true,false,14)) 642 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl

theorem way1LQ1 : From (some (true,false,16)) 1 (some 3) := by
  unfold From seed
  exact (cert (some (true,false,16)) 3 (block 0 1 24) (R 4 (zero 7 []) (one 1 (zero 1 (one 2 (zero 24 []))))) rfl).stop rfl rfl

theorem way0RQ0 : From (some (false,true,16)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,16)) 4 (block 0 0 24) (R 6 (zero 7 []) (zero 3 (one 1 (zero 23 [])))) rfl).lift (leftForever 6 true 7 (zero 2 (one 1 (zero 23 []))) rfl (fun _ => rfl))

theorem way0RQ2 : From (some (false,true,16)) 2 none := by
  unfold From seed
  exact (cert (some (false,true,16)) 481 (block 0 2 24) (R 7 (zero 6 []) (zero 2 (one 9 (zero 19 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 9 (zero 19 []))) rfl (fun _ => rfl))


end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.way0RQ2
