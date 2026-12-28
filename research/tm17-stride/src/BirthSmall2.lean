import BirthTools
-- Generated trace certificates. Every transition is checked in Lean.
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
namespace TM17.Stride.Birth
open Dual (Slot counter)

theorem waystop2 : From none 2 (some 0) := by
  unfold From seed
  exact (cert none 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl).stop rfl rfl

theorem way1LA0 : From (some (true,false,0)) 0 none := by
  unfold From seed
  exact pump 13 false (fun w => (one 2 (zero 1 w))) (zero 7 []) 23 14 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,0)) 3 (block 0 0 24) (R 13 (one 2 (zero 8 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RA1 : From (some (false,true,0)) 1 none := by
  unfold From seed
  exact pump 0 false (fun w => (zero 1 w)) (zero 2 (one 1 (zero 7 []))) 23 5 0
    (fun w => (zero 2 (one 2 (zero 1 w)))) (cert (some (false,true,0)) 1 (block 0 1 24) (R 0 (zero 3 (one 1 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RA2 : From (some (true,true,0)) 2 none := by
  unfold From seed
  exact pump 0 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 2 (zero 7 []))) 23 5 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,true,0)) 1 (block 0 2 24) (R 0 (one 1 (zero 2 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LB1 : From (some (true,false,1)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,1)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 4 (one 1 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 3 (one 1 (zero 24 []))) rfl (fun _ => rfl))

theorem way1RB0 : From (some (true,true,1)) 0 (some 2) := by
  unfold From seed
  exact (cert (some (true,true,1)) 2 (block 0 0 24) (R 4 (zero 9 []) (one 1 (zero 24 []))) rfl).stop rfl rfl

theorem way1RB2 : From (some (true,true,1)) 2 (some 2) := by
  unfold From seed
  exact (cert (some (true,true,1)) 2 (block 0 2 24) (R 4 (zero 2 (one 2 (zero 7 []))) (one 1 (zero 24 []))) rfl).stop rfl rfl

theorem way0LC2 : From (some (false,false,2)) 2 none := by
  unfold From seed
  exact (cert (some (false,false,2)) 11 (block 0 2 24) (R 7 (zero 6 []) (zero 2 (one 2 (zero 26 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 2 (zero 26 []))) rfl (fun _ => rfl))

theorem way0RC1 : From (some (false,true,2)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,2)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 4 (one 2 (zero 23 [])))) rfl).lift (leftForever 7 true 6 (zero 3 (one 2 (zero 23 []))) rfl (fun _ => rfl))

theorem way1RC2 : From (some (true,true,2)) 2 none := by
  unfold From seed
  exact (cert (some (true,true,2)) 351 (block 0 2 24) (R 7 (zero 6 []) (zero 2 (one 11 (zero 17 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 11 (zero 17 []))) rfl (fun _ => rfl))

theorem way0RF1 : From (some (false,true,5)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,5)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 2 (zero 1 (one 1 (zero 23 [])))))) rfl).lift (leftForever 7 true 6 (zero 1 (one 2 (zero 1 (one 1 (zero 23 []))))) rfl (fun _ => rfl))

theorem way0LG0 : From (some (false,false,6)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,6)) 1 (block 0 0 24) (R 6 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 6 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way0LG2 : From (some (false,false,6)) 2 (some 57) := by
  unfold From seed
  exact (cert (some (false,false,6)) 57 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way1LG2 : From (some (true,false,6)) 2 (some 626) := by
  unfold From seed
  exact (cert (some (true,false,6)) 626 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl

theorem way1RH2 : From (some (true,true,7)) 2 none := by
  unfold From seed
  exact pump 7 false (fun w => (one 1 (zero 2 w))) (one 2 (zero 7 [])) 23 10 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,7)) 1 (block 0 2 24) (R 7 (one 1 (zero 2 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LI1 : From (some (false,false,8)) 1 none := by
  unfold From seed
  exact pump 8 false (fun w => w) (zero 1 (one 1 (zero 7 []))) 25 6 1
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (false,false,8)) 1 (block 0 1 24) (R 8 (zero 1 (one 1 (zero 7 []))) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LI1 : From (some (true,false,8)) 1 none := by
  unfold From seed
  exact pump 0 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 1 (zero 7 []))) 23 7 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,false,8)) 3 (block 0 1 24) (R 0 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RI1 : From (some (false,true,8)) 1 none := by
  unfold From seed
  exact pump 8 false (fun w => w) (zero 3 (one 1 (zero 7 []))) 23 6 0
    (fun w => (zero 3 (one 2 (zero 1 w)))) (cert (some (false,true,8)) 1 (block 0 1 24) (R 8 (zero 3 (one 1 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RI1 : From (some (true,true,8)) 1 none := by
  unfold From seed
  exact pump 8 false (fun w => w) (one 1 (zero 2 (one 1 (zero 7 [])))) 23 6 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,true,8)) 1 (block 0 1 24) (R 8 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LJ1 : From (some (false,false,9)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,9)) 9 (block 0 1 24) (R 6 (zero 7 []) (zero 28 [])) rfl).lift (leftForever 6 true 7 (zero 27 []) rfl (fun _ => rfl))

theorem way1LJ1 : From (some (true,false,9)) 1 (some 10) := by
  unfold From seed
  exact (cert (some (true,false,9)) 10 (block 0 1 24) (R 4 (one 1 (zero 7 [])) (one 1 (zero 1 (one 2 (zero 23 []))))) rfl).stop rfl rfl

theorem way0RJ1 : From (some (false,true,9)) 1 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (one 1 (zero 7 [])) 23 1 0
    (fun w => (zero 1 w)) (cert (some (false,true,9)) 1 (block 0 1 24) (R 9 (zero 3 (one 1 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RJ1 : From (some (true,true,9)) 1 none := by
  unfold From seed
  exact pump 9 false (fun w => (one 1 w)) (zero 2 (one 1 (zero 7 []))) 23 1 0
    (fun w => (one 1 w)) (cert (some (true,true,9)) 1 (block 0 1 24) (R 9 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LK1 : From (some (false,false,10)) 1 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (zero 6 []) 24 4 0
    (fun w => (one 1 (zero 1 w))) (cert (some (false,false,10)) 0 (block 0 1 24) (R 9 (zero 2 (one 1 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LK1 : From (some (true,false,10)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,10)) 17 (block 0 1 24) (R 6 (zero 9 []) (zero 26 [])) rfl).lift (leftForever 6 true 9 (zero 25 []) rfl (fun _ => rfl))

theorem way0RK1 : From (some (false,true,10)) 1 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (zero 6 []) 24 4 0
    (fun w => (zero 2 (one 1 (zero 1 w)))) (cert (some (false,true,10)) 0 (block 0 1 24) (R 9 (zero 2 (one 1 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RK1 : From (some (true,true,10)) 1 none := by
  unfold From seed
  exact pump 10 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 1 (zero 7 []))) 23 4 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,true,10)) 1 (block 0 1 24) (R 10 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LL0 : From (some (true,false,11)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,11)) 6 (block 0 0 24) (R 7 (zero 7 []) (zero 3 (one 1 (zero 23 [])))) rfl).lift (leftForever 7 true 7 (zero 2 (one 1 (zero 23 []))) rfl (fun _ => rfl))

theorem way1RL0 : From (some (true,true,11)) 0 none := by
  unfold From seed
  exact pump 11 false (fun w => (one 1 (zero 1 w))) (zero 8 []) 23 15 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,true,11)) 1 (block 0 0 24) (R 11 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RL1 : From (some (true,true,11)) 1 none := by
  unfold From seed
  exact pump 11 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 1 (zero 7 []))) 23 15 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,true,11)) 1 (block 0 1 24) (R 11 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LM1 : From (some (false,false,12)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,12)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 1 (zero 26 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 1 (zero 26 []))) rfl (fun _ => rfl))

theorem way0RM0 : From (some (false,true,12)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,12)) 2 (block 0 0 24) (R 6 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way0RM2 : From (some (false,true,12)) 2 (some 630) := by
  unfold From seed
  exact (cert (some (false,true,12)) 630 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl

theorem way1LP2 : From (some (true,false,15)) 2 (some 646) := by
  unfold From seed
  exact (cert (some (true,false,15)) 646 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl


end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.way1LP2
