import C41Blank
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
open Boot37
variable {k : ℕ} {M : Machine k} {X Y z : Fin k}
variable (c : Fresh12Clean M) (S : Setting c X Y z)
set_option maxHeartbeats 800000

theorem stop0
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (v : act M Y true = some (false,true,c.qP))
    (w : act M z true = some (false,false,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := right c v [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

theorem stop1
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (v : act M Y true = some (true,false,c.qP))
    (w : act M z true = some (true,false,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := left c v [] [true] (2) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [true,true] (0) (by change false ≠ true;decide)
  have t5 := right c c.cO1 [] [true] (2) (by change false ≠ true;decide)
  have t6 := right c c.cL1 [true] [] (1) (by change false ≠ true;decide)
  apply ((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).lost
  apply pump c (fun tail => box c.qF (tail) false []) _ [true,true]
  intro tail
  have t7 := pushR c c.cF0 (tail) [] (0) (by change false ≠ true;decide)
  exact ⟨(false::tail),t7⟩

include S in
theorem stop2
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (v : act M Y true = some (true,false,c.qO))
    (w : act M z true = some (true,false,Y)) : Lost c (box c.qO [] false []) := by
  apply pump c (fun tail => box c.qO [] false (tail)) _ []
  intro tail
  have t0 := pushL c o [] (tail) (0) (by change false ≠ true;decide)
  have t1 := right c x [] (true::tail) (0) (by change false ≠ true;decide)
  have t2 := pushL c w [true] (tail) (-1) (by change true ≠ false;decide)
  have t3 := first_left c (X:=Y) (by have := separated c S;grind) v (true::tail)
  exact ⟨(true::true::tail),(((t0.chain t1).chain t2).chain t3)⟩

theorem stop3
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (v : act M Y true = some (false,true,c.qO))
    (w : act M z true = some (false,false,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := right c v [] [] (1) (by change false ≠ true;decide)
  exact (((t0.chain t1).chain t2).chain t3).loop

theorem stop4
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (v : act M Y true = some (false,false,c.qP))
    (w : act M z true = some (false,false,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := left c v [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

theorem stop5
    (o : act M c.qO false = some (true,false,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,true,z))
    (v : act M Y true = some (false,true,c.qP))
    (w : act M z true = some (true,false,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := right c v [] [true] (2) (by change false ≠ true;decide)
  have t4 := right c p [] [] (1) (by change false ≠ true;decide)
  have t5 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact (((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).loop

theorem stop6
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (w : act M z true = some (false,true,c.qO)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  apply t0.lost
  apply pump c (fun tail => box X (tail) false [true]) _ []
  intro tail
  have t1 := pushR c x (tail) [true] (0) (by change false ≠ true;decide)
  have t2 := pushR c w (true::tail) [] (1) (by change false ≠ true;decide)
  have t3 := left c o (false::true::tail) [] (0) (by change false ≠ true;decide)
  exact ⟨(true::tail),((t1.chain t2).chain t3)⟩

theorem stop7
    (o : act M c.qO false = some (true,false,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,true,z))
    (w : act M z true = some (false,false,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := right c p [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

theorem stop8
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (w : act M z true = some (false,true,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  apply t0.lost
  apply pump c (fun tail => box X (tail) false [true]) _ []
  intro tail
  have t1 := pushR c x (tail) [true] (0) (by change false ≠ true;decide)
  have t2 := pushR c w (true::tail) [] (1) (by change false ≠ true;decide)
  have t3 := pushR c c.cP0 (false::true::tail) [] (0) (by change false ≠ true;decide)
  have t4 := left c o (false::false::true::tail) [] (0) (by change false ≠ true;decide)
  exact ⟨(false::true::tail),(((t1.chain t2).chain t3).chain t4)⟩

theorem stop9
    (o : act M c.qO false = some (true,false,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,true,z))
    (w : act M z true = some (true,false,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := right c p [] [true] (2) (by change false ≠ true;decide)
  have t4 := right c p [] [] (1) (by change false ≠ true;decide)
  have t5 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact (((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).loop

include S in
theorem stop10
    (o : act M c.qO false = some (true,false,X))
    (x : act M X false = some (true,true,z))
    (v : act M Y true = some (false,false,X))
    (w : act M z true = some (true,false,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := right c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t3 := left c v [] [true] (2) (by change false ≠ true;decide)
  have t4 := right c x [] [false,true] (0) (by change false ≠ true;decide)
  apply ((((t0.chain t1).chain t2).chain t3).chain t4).lost
  exact stuck c S.leg.stop rfl

include S in
theorem stop11
    (p : act M c.qP true = some (true,false,Y))
    (u : act M X true = some (true,false,c.qO))
    (v : act M Y true = some (false,false,X)) : False := by
  have t0 := Go.stepL p [true,true,true,false,false] [true,true,false]
  have t1 := Go.stepL v [true,true,false,false] [true,true,true,false]
  have t2 := Go.stepL u [true,false,false] [false,true,true,true,false]
  have t3 := Go.stepR c.cO1 [false,false] [true,false,true,true,true,false]
  have t4 := Go.stepR c.cL1 [true,false,false] [false,true,true,true,false]
  have t5 := Go.stepR c.cF0 [true,true,false,false] [true,true,true,false]
  have t6 := Go.stepL c.cF1 [false,true,true,false,false] [true,true,false]
  have t7 := Go.stepL c.cM0 [true,true,false,false] [true,true,true,false]
  have t8 := Go.stepL c.cG1 [true,false,false] [true,true,true,true,false]
  have t9 := Go.stepL c.cH1 [false,false] [true,true,true,true,true,false]
  have t10 := Go.stepR c.cI0 [false] [false,true,true,true,true,true,false]
  have t11 := Go.stepR c.cA0 [false,false] [true,true,true,true,true,false]
  have t12 := Go.stepR c.cA1 [true,false,false] [true,true,true,true,false]
  have t13 := Go.stepR c.cK1 [true,true,false,false] [true,true,true,false]
  have f : Run1 M (c.bndTape 2) (c.bndTape 2) :=
    ⟨14,by decide,(((((((((((((t0.plus t1).plus t2).plus t3).plus t4).plus t5).plus t6).plus t7).plus t8).plus t9).plus t10).plus t11).plus t12).plus t13)⟩
  exact stop_forbids_forever (unit_two c S.leg) S.leg.stop (forever_cycle f.reaches)

theorem stop12
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,Y))
    (v : act M Y true = some (true,true,z))
    (w : act M z true = some (false,true,c.qO)) : Lost c (box c.qO [] false []) := by
  apply pump c (fun tail => box c.qO (tail) false []) _ []
  intro tail
  have t0 := pushR c o (tail) [] (0) (by change false ≠ true;decide)
  have t1 := left c x (true::tail) [] (0) (by change false ≠ true;decide)
  have t2 := pushR c v (tail) [true] (2) (by change false ≠ true;decide)
  have t3 := pushR c w (true::tail) [] (1) (by change false ≠ true;decide)
  exact ⟨(false::true::tail),(((t0.chain t1).chain t2).chain t3)⟩

theorem stop13
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,Y))
    (v : act M Y true = some (true,true,z))
    (w : act M z true = some (false,false,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c v [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t4 := right c p [] [] (1) (by change false ≠ true;decide)
  have t5 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact (((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).loop

theorem stop14
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,Y))
    (v : act M Y true = some (true,true,z))
    (w : act M z true = some (false,true,c.qP)) : Lost c (box c.qO [] false []) := by
  apply pump c (fun tail => box c.qO (tail) false []) _ []
  intro tail
  have t0 := pushR c o (tail) [] (0) (by change false ≠ true;decide)
  have t1 := left c x (true::tail) [] (0) (by change false ≠ true;decide)
  have t2 := pushR c v (tail) [true] (2) (by change false ≠ true;decide)
  have t3 := pushR c w (true::tail) [] (1) (by change false ≠ true;decide)
  have t4 := pushR c c.cP0 (false::true::tail) [] (0) (by change false ≠ true;decide)
  exact ⟨(false::false::true::tail),((((t0.chain t1).chain t2).chain t3).chain t4)⟩

theorem stop15
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,Y))
    (v : act M Y true = some (true,true,z))
    (w : act M z true = some (true,false,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c v [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c w [true] [] (1) (by change false ≠ true;decide)
  have t4 := right c p [] [true] (2) (by change false ≠ true;decide)
  have t5 := right c p [] [] (1) (by change false ≠ true;decide)
  have t6 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).loop

theorem stop16
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,Y))
    (v : act M Y true = some (false,true,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c v [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c p [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

include S in
theorem stop17
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,Y))
    (u : act M X true = some (true,true,z))
    (v : act M Y true = some (true,false,c.qO))
    (w : act M z true = some (true,false,z)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := left c v [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c o [] [true,true] (0) (by change false ≠ true;decide)
  have t4 := right c u [true] [true] (2) (by change false ≠ true;decide)
  have t5 := left c w [true,true] [] (1) (by change false ≠ true;decide)
  have t6 := left c w [true] [true] (2) (by change false ≠ true;decide)
  have t7 := left c w [] [true,true] (4) (by change false ≠ true;decide)
  apply (((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).chain t7).lost
  exact stuck c S.leg.stop rfl

theorem stop18
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,Y))
    (u : act M X true = some (false,true,c.qP))
    (v : act M Y true = some (false,true,X)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c v [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c u [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.stop0
#print axioms Goldbach18F12.Clean34.Low41.stop18
