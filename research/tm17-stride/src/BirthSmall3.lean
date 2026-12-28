import BirthTools
-- Generated trace certificates. Every transition is checked in Lean.
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
namespace TM17.Stride.Birth
open Dual (Slot counter)

theorem way0LA0 : From (some (false,false,0)) 0 none := by
  unfold From seed
  exact pump 0 false (fun w => (zero 1 w)) (zero 7 []) 25 5 1
    (fun w => (one 2 (zero 1 w))) (cert (some (false,false,0)) 1 (block 0 0 24) (R 0 (zero 8 []) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LA1 : From (some (true,false,0)) 1 none := by
  unfold From seed
  exact pump 13 false (fun w => (one 2 (zero 1 w))) (one 1 (zero 7 [])) 23 14 0
    (fun w => (one 3 (zero 1 w))) (cert (some (true,false,0)) 3 (block 0 1 24) (R 13 (one 2 (zero 1 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RA2 : From (some (false,true,0)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 5 0
    (fun w => (zero 2 (one 2 (zero 1 w)))) (cert (some (false,true,0)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LB0 : From (some (false,false,1)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,1)) 3 (block 0 0 24) (R 6 (zero 6 []) (zero 28 [])) rfl).lift (leftForever 6 true 6 (zero 27 []) rfl (fun _ => rfl))

theorem way0RB0 : From (some (false,true,1)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,1)) 3 (block 0 0 24) (R 6 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 6 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way1RB1 : From (some (true,true,1)) 1 (some 2) := by
  unfold From seed
  exact (cert (some (true,true,1)) 2 (block 0 1 24) (R 4 (zero 2 (one 1 (zero 7 []))) (one 1 (zero 24 []))) rfl).stop rfl rfl

theorem way0LC0 : From (some (false,false,2)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,2)) 5 (block 0 0 24) (R 6 (zero 4 []) (zero 3 (one 2 (zero 25 [])))) rfl).lift (leftForever 6 true 4 (zero 2 (one 2 (zero 25 []))) rfl (fun _ => rfl))

theorem way1LC0 : From (some (true,false,2)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,2)) 5 (block 0 0 24) (R 6 (zero 4 []) (zero 3 (one 3 (zero 24 [])))) rfl).lift (leftForever 6 true 4 (zero 2 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RC0 : From (some (false,true,2)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,2)) 5 (block 0 0 24) (R 6 (zero 6 []) (zero 3 (one 2 (zero 23 [])))) rfl).lift (leftForever 6 true 6 (zero 2 (one 2 (zero 23 []))) rfl (fun _ => rfl))

theorem way1RC1 : From (some (true,true,2)) 1 none := by
  unfold From seed
  exact (cert (some (true,true,2)) 16 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 4 (zero 23 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 4 (zero 23 []))) rfl (fun _ => rfl))

theorem way0LD2 : From (some (false,false,3)) 2 none := by
  unfold From seed
  exact pump 3 false (fun w => (zero 1 w)) (one 2 (zero 7 [])) 25 3 1
    (fun w => (zero 1 w)) (cert (some (false,false,3)) 1 (block 0 2 24) (R 3 (zero 1 (one 2 (zero 7 []))) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RD1 : From (some (false,true,3)) 1 none := by
  unfold From seed
  exact pump 3 false (fun w => (zero 1 w)) (zero 2 (one 1 (zero 7 []))) 23 3 0
    (fun w => (zero 3 w)) (cert (some (false,true,3)) 1 (block 0 1 24) (R 3 (zero 3 (one 1 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RD1 : From (some (true,true,3)) 1 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (zero 6 []) 24 3 0
    (fun w => (zero 1 (one 1 (zero 1 w)))) (cert (some (true,true,3)) 0 (block 0 1 24) (R 9 (zero 2 (one 1 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LE1 : From (some (false,false,4)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,4)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 1 (zero 26 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 1 (zero 26 []))) rfl (fun _ => rfl))

theorem way1LE2 : From (some (true,false,4)) 2 (some 57) := by
  unfold From seed
  exact (cert (some (true,false,4)) 57 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way0LF0 : From (some (false,false,5)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,5)) 3 (block 0 0 24) (R 6 (zero 6 []) (zero 2 (one 1 (zero 25 [])))) rfl).lift (leftForever 6 true 6 (zero 1 (one 1 (zero 25 []))) rfl (fun _ => rfl))

theorem way0LF2 : From (some (false,false,5)) 2 (some 23) := by
  unfold From seed
  exact (cert (some (false,false,5)) 23 (block 0 2 24) (R 4 (one 1 (zero 7 [])) (one 1 (zero 1 (one 2 (zero 24 []))))) rfl).stop rfl rfl

theorem way1LF2 : From (some (true,false,5)) 2 (some 35) := by
  unfold From seed
  exact (cert (some (true,false,5)) 35 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way1RF0 : From (some (true,true,5)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,5)) 7 (block 0 0 24) (R 7 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 7 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way0LG1 : From (some (false,false,6)) 1 none := by
  unfold From seed
  exact (cert (some (false,false,6)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 2 (zero 25 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 2 (zero 25 []))) rfl (fun _ => rfl))

theorem way1LG0 : From (some (true,false,6)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,6)) 1 (block 0 0 24) (R 6 (zero 8 []) (zero 1 (one 1 (zero 24 [])))) rfl).lift (leftForever 6 true 8 (one 1 (zero 24 [])) rfl (fun _ => rfl))

theorem way1LG1 : From (some (true,false,6)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,6)) 4 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RG0 : From (some (false,true,6)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,6)) 1 (block 0 0 24) (R 6 (zero 10 []) (zero 24 [])) rfl).lift (leftForever 6 true 10 (zero 23 []) rfl (fun _ => rfl))

theorem way0RG1 : From (some (false,true,6)) 1 none := by
  unfold From seed
  exact (cert (some (false,true,6)) 6 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 4 (zero 23 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 4 (zero 23 []))) rfl (fun _ => rfl))

theorem way0RG2 : From (some (false,true,6)) 2 none := by
  unfold From seed
  exact (cert (some (false,true,6)) 331 (block 0 2 24) (R 7 (zero 6 []) (zero 2 (one 11 (zero 17 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 11 (zero 17 []))) rfl (fun _ => rfl))

theorem way1RG2 : From (some (true,true,6)) 2 none := by
  unfold From seed
  exact (cert (some (true,true,6)) 247 (block 0 2 24) (R 7 (zero 6 []) (zero 2 (one 11 (zero 17 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 11 (zero 17 []))) rfl (fun _ => rfl))

theorem way1LI0 : From (some (true,false,8)) 0 none := by
  unfold From seed
  exact pump 0 false (fun w => (one 1 (zero 1 w))) (zero 8 []) 23 7 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,false,8)) 3 (block 0 0 24) (R 0 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RI0 : From (some (false,true,8)) 0 none := by
  unfold From seed
  exact pump 8 false (fun w => w) (zero 10 []) 23 6 0
    (fun w => (zero 3 (one 2 (zero 1 w)))) (cert (some (false,true,8)) 1 (block 0 0 24) (R 8 (zero 10 []) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RI0 : From (some (true,true,8)) 0 none := by
  unfold From seed
  exact pump 8 false (fun w => w) (one 1 (zero 9 [])) 23 6 0
    (fun w => (one 1 (zero 2 (one 2 (zero 1 w))))) (cert (some (true,true,8)) 1 (block 0 0 24) (R 8 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LJ0 : From (some (false,false,9)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,9)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 9 false 9 (zero 24 []) rfl (fun _ => rfl))

theorem way1LJ0 : From (some (true,false,9)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,9)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 9 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way0RJ0 : From (some (false,true,9)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (zero 6 []) 24 1 0
    (fun w => (zero 1 w)) (cert (some (false,true,9)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RJ2 : From (some (false,true,9)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (one 2 (zero 7 [])) 23 1 0
    (fun w => (zero 1 w)) (cert (some (false,true,9)) 1 (block 0 2 24) (R 9 (zero 3 (one 2 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RJ2 : From (some (true,true,9)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (one 1 w)) (zero 2 (one 2 (zero 7 []))) 23 1 0
    (fun w => (one 1 w)) (cert (some (true,true,9)) 1 (block 0 2 24) (R 9 (one 1 (zero 2 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LK2 : From (some (false,false,10)) 2 none := by
  unfold From seed
  exact pump 10 false (fun w => (zero 1 w)) (one 2 (zero 7 [])) 25 4 1
    (fun w => (one 1 (zero 1 w))) (cert (some (false,false,10)) 1 (block 0 2 24) (R 10 (zero 1 (one 2 (zero 7 []))) (zero 26 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LK2 : From (some (true,false,10)) 2 (some 31) := by
  unfold From seed
  exact (cert (some (true,false,10)) 31 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way1RK0 : From (some (true,true,10)) 0 none := by
  unfold From seed
  exact pump 10 false (fun w => (one 1 (zero 1 w))) (zero 8 []) 23 4 0
    (fun w => (zero 1 (one 2 (zero 1 w)))) (cert (some (true,true,10)) 1 (block 0 0 24) (R 10 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LL0 : From (some (false,false,11)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,11)) 8 (block 0 0 24) (R 7 (zero 7 []) (zero 27 [])) rfl).lift (leftForever 7 true 7 (zero 26 []) rfl (fun _ => rfl))

theorem way0RL0 : From (some (false,true,11)) 0 none := by
  unfold From seed
  exact (cert (some (false,true,11)) 8 (block 0 0 24) (R 7 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 7 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way1RL2 : From (some (true,true,11)) 2 none := by
  unfold From seed
  exact pump 11 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 2 (zero 7 []))) 23 15 0
    (fun w => (zero 1 (one 3 (zero 1 w)))) (cert (some (true,true,11)) 1 (block 0 2 24) (R 11 (one 1 (zero 2 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LM0 : From (some (true,false,12)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,12)) 2 (block 0 0 24) (R 6 (zero 7 []) (zero 2 (one 1 (zero 24 [])))) rfl).lift (leftForever 6 true 7 (zero 1 (one 1 (zero 24 []))) rfl (fun _ => rfl))

theorem way1LM2 : From (some (true,false,12)) 2 (some 57) := by
  unfold From seed
  exact (cert (some (true,false,12)) 57 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way0LN0 : From (some (false,false,13)) 0 none := by
  unfold From seed
  exact (cert (some (false,false,13)) 4 (block 0 0 24) (R 6 (zero 7 []) (zero 27 [])) rfl).lift (leftForever 6 true 7 (zero 26 []) rfl (fun _ => rfl))

theorem way1LN0 : From (some (true,false,13)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,13)) 5 (block 0 0 24) (R 6 (zero 8 []) (zero 26 [])) rfl).lift (leftForever 6 true 8 (zero 25 []) rfl (fun _ => rfl))

theorem way1LN2 : From (some (true,false,13)) 2 (some 61) := by
  unfold From seed
  exact (cert (some (true,false,13)) 61 (block 0 2 24) (R 4 (one 1 (zero 1 (one 3 (zero 7 [])))) (one 1 (zero 23 []))) rfl).stop rfl rfl

theorem way0LO0 : From (some (false,false,14)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (zero 6 []) 24 2 0
    (fun w => w) (cert (some (false,false,14)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LO2 : From (some (false,false,14)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 2 0
    (fun w => w) (cert (some (false,false,14)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LO1 : From (some (true,false,14)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,14)) 12 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RO0 : From (some (false,true,14)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (zero 6 []) 24 2 0
    (fun w => (zero 2 w)) (cert (some (false,true,14)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RO1 : From (some (false,true,14)) 1 none := by
  unfold From seed
  exact pump 14 false (fun w => (zero 2 w)) (zero 1 (one 1 (zero 7 []))) 23 2 0
    (fun w => (zero 2 w)) (cert (some (false,true,14)) 1 (block 0 1 24) (R 14 (zero 3 (one 1 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RO2 : From (some (false,true,14)) 2 none := by
  unfold From seed
  exact pump 14 false (fun w => (zero 2 w)) (zero 1 (one 2 (zero 7 []))) 23 2 0
    (fun w => (zero 2 w)) (cert (some (false,true,14)) 1 (block 0 2 24) (R 14 (zero 3 (one 2 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RO0 : From (some (true,true,14)) 0 none := by
  unfold From seed
  exact pump 14 false (fun w => (one 1 (zero 1 w))) (zero 8 []) 23 2 0
    (fun w => (one 1 (zero 1 w))) (cert (some (true,true,14)) 1 (block 0 0 24) (R 14 (one 1 (zero 9 [])) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RO1 : From (some (true,true,14)) 1 none := by
  unfold From seed
  exact pump 14 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 1 (zero 7 []))) 23 2 0
    (fun w => (one 1 (zero 1 w))) (cert (some (true,true,14)) 1 (block 0 1 24) (R 14 (one 1 (zero 2 (one 1 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RO2 : From (some (true,true,14)) 2 none := by
  unfold From seed
  exact pump 14 false (fun w => (one 1 (zero 1 w))) (zero 1 (one 2 (zero 7 []))) 23 2 0
    (fun w => (one 1 (zero 1 w))) (cert (some (true,true,14)) 1 (block 0 2 24) (R 14 (one 1 (zero 2 (one 2 (zero 7 [])))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LP0 : From (some (false,false,15)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (zero 6 []) 24 4 0
    (fun w => w) (cert (some (false,false,15)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LP1 : From (some (false,false,15)) 1 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 1 (zero 1 w)))) (zero 6 []) 24 4 0
    (fun w => w) (cert (some (false,false,15)) 0 (block 0 1 24) (R 9 (zero 2 (one 1 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0LP2 : From (some (false,false,15)) 2 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 2 (one 2 (zero 1 w)))) (zero 6 []) 24 4 0
    (fun w => w) (cert (some (false,false,15)) 0 (block 0 2 24) (R 9 (zero 2 (one 2 (zero 7 []))) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way1LP0 : From (some (true,false,15)) 0 none := by
  unfold From seed
  exact (cert (some (true,false,15)) 10 (block 0 0 24) (R 6 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way1LP1 : From (some (true,false,15)) 1 none := by
  unfold From seed
  exact (cert (some (true,false,15)) 14 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way0RP0 : From (some (false,true,15)) 0 none := by
  unfold From seed
  exact pump 9 false (fun w => (zero 3 w)) (zero 6 []) 24 4 0
    (fun w => (zero 2 w)) (cert (some (false,true,15)) 0 (block 0 0 24) (R 9 (zero 9 []) (zero 25 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RP1 : From (some (false,true,15)) 1 none := by
  unfold From seed
  exact pump 15 false (fun w => (zero 2 w)) (zero 1 (one 1 (zero 7 []))) 23 4 0
    (fun w => (zero 2 w)) (cert (some (false,true,15)) 1 (block 0 1 24) (R 15 (zero 3 (one 1 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way0RP2 : From (some (false,true,15)) 2 none := by
  unfold From seed
  exact pump 15 false (fun w => (zero 2 w)) (zero 1 (one 2 (zero 7 []))) 23 4 0
    (fun w => (zero 2 w)) (cert (some (false,true,15)) 1 (block 0 2 24) (R 15 (zero 3 (one 2 (zero 7 []))) (zero 24 [])) rfl) (by decide) (fun _ => rfl)

theorem way1RP0 : From (some (true,true,15)) 0 none := by
  unfold From seed
  exact (cert (some (true,true,15)) 12 (block 0 0 24) (R 6 (zero 9 []) (zero 25 [])) rfl).lift (leftForever 6 true 9 (zero 24 []) rfl (fun _ => rfl))

theorem way1RP1 : From (some (true,true,15)) 1 none := by
  unfold From seed
  exact (cert (some (true,true,15)) 16 (block 0 1 24) (R 7 (zero 6 []) (zero 2 (one 3 (zero 24 [])))) rfl).lift (leftForever 7 true 6 (zero 1 (one 3 (zero 24 []))) rfl (fun _ => rfl))

theorem way1RP2 : From (some (true,true,15)) 2 (some 650) := by
  unfold From seed
  exact (cert (some (true,true,15)) 650 (block 0 2 24) (R 4 (one 1 (zero 1 (one 8 (zero 7 [])))) (one 1 (zero 18 []))) rfl).stop rfl rfl


end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.way1RP2
