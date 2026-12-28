import BirthTools
-- Generated trace certificates. Every transition is checked in Lean.
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
namespace TM17.Stride.Birth
open Dual (Slot counter)

theorem waystop1 : From none 1 (some 0) := by
  unfold From seed
  exact (cert none 0 (block 0 1 24) (R 9 (zero 2 (one 1 (zero 7 []))) (zero 25 [])) rfl).stop rfl rfl

theorem way0LA2 : From (some (false,false,0)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 5 0
    (fun w => (one 2 (zero 1 w))) (cert (some (false,false,0)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LA2 : From (some (true,false,0)) 2 none := by
  unfold From seed
  exact pump 13 false (fun w => (one 2 (zero 1 w))) (one 2 (zero 7 [])) 23 14 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,0)) 3 (block 0 2 24) (R 13 (one 2 (zero 1 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RA1 : From (some (true,true,0)) 1 none := by
  unfold From seed
  exact pump 0 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 1 (zero 7 []))) 23 5 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,true,0)) 1 (block 0 1 24) (R 0 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LB0 : From (some (true,false,1)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,1)) 3 (block 0 0 24) (R 6 (zero 6 []) (zero 3 (one 1 (zero 24 [])))) rfl).lift (leftForever 6 true 6 (zero 2 (one 1 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RB2 : From (some (false,true,1)) 2 (some 59) := by
  unfold From seed
  exact (cert (some (false,true,1)) 59 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way1LC2 : From (some (true,false,2)) 2 none := by
  unfold From seed
  exact (cert (some (true,false,2)) 13 (block 0 2 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 25 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 25 []))) rfl (fun _ => rfl))

theorem way1RC0 : From (some (true,true,2)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,2)) 11 (block 0 0 24) (R 6 (zero 10 []) (zero 24 [])) rfl).lift (leftForever 6 true 10 (zero 23 []) rfl (fun _ => rfl))

theorem way0LD1 : From (some (false,false,3)) 1 none := by
  unfold From seed
  exact pump 3 false (fun w => (zero 1 w)) (one 1 (zero 7 [])) 25 3 1
    (fun w => (zero 1 w)) (cert (some (false,false,3)) 1 (block 0 1 24) (R 3 (zero 1 (one 1 (zero 7 []))) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RD0 : From (some (false,true,3)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (zero 6 []) 24 3 0
    (fun w => (zero 3 w)) (cert (some (false,true,3)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RD0 : From (some (true,true,3)) 0 none := by
  unfold From seed
  exact pump 3 false (fun w => (one 1 (zero 1 w))) (zero 8 []) 23 3 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,3)) 1 (block 0 0 24) (R 3 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LE0 : From (some (false,false,4)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,4)) 2 (block 0 0 24) (R 6 (zero 7 []) (zero 27 [])) rfl).lift (leftForever 6 true 7 (zero 26 []) rfl (fun _ => rfl))

theorem way1LE1 : From (some (true,false,4)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,4)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 1 (zero 1 (one 1 (zero 24 [])))))) rfl).lift (leftForever 7 true 6 (zero 1 (one 1 (zero 1 (one 1 (zero 24 []))))) rfl (fun _ => rfl))

theorem way0RE1 : From (some (false,true,4)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,4)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way1RE0 : From (some (true,true,4)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,4)) 3 (block 0 0 24) (R 7 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 7 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way0LF1 : From (some (false,false,5)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,5)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 3 (one 1 (zero 25 [])))) rfl).lift (leftForever 7 true 6 (zero 2 (one 1 (zero 25 []))) rfl (fun _ => rfl))

theorem way1LF0 : From (some (true,false,5)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,5)) 3 (block 0 0 24) (R 6 (zero 6 []) (zero 2 (one 2 (zero 24 [])))) rfl).lift (leftForever 6 true 6 (zero 1 (one 2 (zero 24 []))) rfl (fun _ => rfl))

theorem way1LF1 : From (some (true,false,5)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,5)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 3 (one 2 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 2 (one 2 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RF0 : From (some (false,true,5)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,5)) 3 (block 0 0 24) (R 6 (zero 8 []) (zero 2 (one 1 (zero 23 [])))) rfl).lift (leftForever 6 true 8 (zero 1 (one 1 (zero 23 []))) rfl (fun _ => rfl))

theorem way0RF2 : From (some (false,true,5)) 2 (some 630) := by
  unfold From seed
  exact (cert (some (false,true,5)) 630 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl

theorem way0LH0 : From (some (false,false,7)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,7)) 1 (block 0 0 24) (R 7 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 7 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way1LH0 : From (some (true,false,7)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,7)) 1 (block 0 0 24) (R 7 (zero 8 []) (zero 1 (one 1 (zero 24 [])))) rfl).lift (leftForever 7 true 8 (one 1 (zero 24 [])) rfl (fun _ => rfl))

theorem way0RH0 : From (some (false,true,7)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,7)) 1 (block 0 0 24) (R 7 (zero 10 []) (zero 24 [])) rfl).lift (leftForever 7 true 10 (zero 23 []) rfl (fun _ => rfl))

theorem way1RH0 : From (some (true,true,7)) 0 none := by
  unfold From seed
  exact pump 7 false (fun w => (one 1 (zero 2 w))) (zero 7 []) 23 10 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,7)) 1 (block 0 0 24) (R 7 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RH1 : From (some (true,true,7)) 1 none := by
  unfold From seed
  exact pump 7 false (fun w => (one 1 (zero 2 w))) (one 1 (zero 7 [])) 23 10 0
    (fun w => (one 4 (zero 2 w))) (cert (some (true,true,7)) 1 (block 0 1 24) (R 7 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LI0 : From (some (false,false,8)) 0 none := by
  unfold From seed
  exact pump 8 false (fun w => w) (zero 8 []) 25 6 1
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (false,false,8)) 1 (block 0 0 24) (R 8 (zero 8 []) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LI2 : From (some (false,false,8)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 6 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (false,false,8)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LI2 : From (some (true,false,8)) 2 none := by
  unfold From seed
  exact pump 0 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 2 (zero 7 []))) 23 7 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,false,8)) 3 (block 0 2 24) (R 0 (one 1 (zero 2 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RI2 : From (some (false,true,8)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 6 0
    (fun w => (zero 3 (one 2 (zero 1 w)))) (cert (some (false,true,8)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RI2 : From (some (true,true,8)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 6 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,true,8)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LJ2 : From (some (false,false,9)) 2 none := by
  unfold From seed
  exact (cert (some (false,false,9)) 11 (block 0 2 24) (R 7 (zero 6 []) (zero 2 (one 1 (zero 27 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 1 (zero 27 []))) rfl (fun _ => rfl))

theorem way1LJ2 : From (some (true,false,9)) 2 (some 10) := by
  unfold From seed
  exact (cert (some (true,false,9)) 10 (block 0 2 24) (R 4 (one 2 (zero 7 [])) (one 1 (zero 1 (one 2 (zero 23 []))))) rfl).stop rfl rfl

theorem way1RJ0 : From (some (true,true,9)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (one 1 w)) (zero 9 []) 23 1 0
    (fun w => (one 1 w)) (cert (some (true,true,9)) 1 (block 0 0 24) (R 9 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LK0 : From (some (false,false,10)) 0 none := by
  unfold From seed
  exact pump 10 false (fun w => (zero 1 w)) (zero 7 []) 25 4 1
    (fun w => (one 1 (zero 1 w))) (cert (some (false,false,10)) 1 (block 0 0 24) (R 10 (zero 8 []) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LK0 : From (some (true,false,10)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,10)) 22 (block 0 0 24) (R 7 (zero 7 []) (zero 2 (one 2 (zero 23 [])))) rfl).lift (leftForever 7 true 7 (zero 1 (one 2 (zero 23 []))) rfl (fun _ => rfl))

theorem way0RK0 : From (some (false,true,10)) 0 none := by
  unfold From seed
  exact pump 10 false (fun w => (zero 1 w)) (zero 9 []) 23 4 0
    (fun w => (zero 2 (one 1 (zero 1 w)))) (cert (some (false,true,10)) 1 (block 0 0 24) (R 10 (zero 10 []) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RK2 : From (some (false,true,10)) 2 none := by
  unfold From seed
  exact pump 10 false (fun w => (zero 1 w)) (zero 2 (one 2 (zero 7 []))) 23 4 0
    (fun w => (zero 2 (one 1 (zero 1 w)))) (cert (some (false,true,10)) 1 (block 0 2 24) (R 10 (zero 3 (one 2 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RK2 : From (some (true,true,10)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 4 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,true,10)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LL1 : From (some (true,false,11)) 1 (some 40) := by
  unfold From seed
  exact (cert (some (true,false,11)) 40 (block 0 1 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 22 []))) rfl).stop rfl rfl

theorem way0LM0 : From (some (false,false,12)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,12)) 2 (block 0 0 24) (R 6 (zero 7 []) (zero 27 [])) rfl).lift (leftForever 6 true 7 (zero 26 []) rfl (fun _ => rfl))

theorem way1LM1 : From (some (true,false,12)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,12)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 1 (zero 1 (one 1 (zero 24 [])))))) rfl).lift (leftForever 7 true 6 (zero 1 (one 1 (zero 1 (one 1 (zero 24 []))))) rfl (fun _ => rfl))

theorem way0RM1 : From (some (false,true,12)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,12)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way1RM0 : From (some (true,true,12)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,12)) 3 (block 0 0 24) (R 7 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 7 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way0LN1 : From (some (false,false,13)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,13)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 1 (zero 26 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 1 (zero 26 []))) rfl (fun _ => rfl))

theorem way1LN1 : From (some (true,false,13)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,13)) 8 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 2 (zero 25 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 2 (zero 25 []))) rfl (fun _ => rfl))

theorem way0RN0 : From (some (false,true,13)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,13)) 4 (block 0 0 24) (R 6 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way0RN1 : From (some (false,true,13)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,13)) 8 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RN2 : From (some (false,true,13)) 2 (some 634) := by
  unfold From seed
  exact (cert (some (false,true,13)) 634 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl

theorem way0LQ0 : From (some (false,false,16)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,16)) 4 (block 0 0 24) (R 6 (zero 5 []) (zero 3 (one 1 (zero 25 [])))) rfl).lift (leftForever 6 true 5 (zero 2 (one 1 (zero 25 []))) rfl (fun _ => rfl))

theorem way0LQ1 : From (some (false,false,16)) 1 (some 3) := by
  unfold From seed
  exact (cert (some (false,false,16)) 3 (block 0 1 24) (R 4 (zero 7 []) (one 1 (zero 1 (one 1 (zero 25 []))))) rfl).stop rfl rfl

theorem way0LQ2 : From (some (false,false,16)) 2 (some 3) := by
  unfold From seed
  exact (cert (some (false,false,16)) 3 (block 0 2 24) (R 4 (one 1 (zero 7 [])) (one 1 (zero 1 (one 1 (zero 25 []))))) rfl).stop rfl rfl

theorem way1LQ0 : From (some (true,false,16)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,16)) 4 (block 0 0 24) (R 6 (zero 5 []) (zero 3 (one 2 (zero 24 [])))) rfl).lift (leftForever 6 true 5 (zero 2 (one 2 (zero 24 []))) rfl (fun _ => rfl))

theorem way1LQ2 : From (some (true,false,16)) 2 (some 3) := by
  unfold From seed
  exact (cert (some (true,false,16)) 3 (block 0 2 24) (R 4 (one 1 (zero 7 [])) (one 1 (zero 1 (one 2 (zero 24 []))))) rfl).stop rfl rfl

theorem way0RQ1 : From (some (false,true,16)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,16)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 1 (zero 2 (one 1 (zero 23 [])))))) rfl).lift (leftForever 7 true 6 (zero 1 (one 1 (zero 2 (one 1 (zero 23 []))))) rfl (fun _ => rfl))

theorem way1RQ0 : From (some (true,true,16)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,16)) 6 (block 0 0 24) (R 6 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way1RQ1 : From (some (true,true,16)) 1 none := by
  unfold From seed
  exact (cert (some (true,true,16)) 10 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way1RQ2 : From (some (true,true,16)) 2 (some 638) := by
  unfold From seed
  exact (cert (some (true,true,16)) 638 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl


end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.way1RQ2
