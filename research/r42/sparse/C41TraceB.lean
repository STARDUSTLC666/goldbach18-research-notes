import C41Blank
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
open Boot37
variable {k : ℕ} {M : Machine k} {X Y z : Fin k}
variable (c : Fresh12Clean M) (S : Setting c X Y z)
set_option maxHeartbeats 800000

theorem stop19
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z))
    (v : act M Y true = some (false,true,c.qO))
    (w : act M z true = some (false,true,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c v [] [] (1) (by change false ≠ true;decide)
  exact (((t0.chain t1).chain t2).chain t3).loop

theorem stop20
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z))
    (v : act M Y true = some (false,true,c.qP))
    (w : act M z true = some (false,true,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c v [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

theorem stop21
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z))
    (v : act M Y true = some (false,true,c.qO))
    (w : act M z true = some (true,true,Y)) : Lost c (box c.qO [] false []) := by
  apply pump c (fun tail => box c.qO (tail) false []) _ []
  intro tail
  have t0 := pushR c o (tail) [] (0) (by change false ≠ true;decide)
  have t1 := left c x (true::tail) [] (0) (by change false ≠ true;decide)
  have t2 := pushR c w (tail) [true] (2) (by change false ≠ true;decide)
  have t3 := pushR c v (true::tail) [] (1) (by change false ≠ true;decide)
  exact ⟨(false::true::tail),(((t0.chain t1).chain t2).chain t3)⟩

theorem stop22
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z))
    (v : act M Y true = some (false,false,c.qP))
    (w : act M z true = some (false,true,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c v [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

theorem stop23
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,z))
    (v : act M Y true = some (false,false,c.qP))
    (w : act M z true = some (true,true,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c v [true] [] (1) (by change false ≠ true;decide)
  have t4 := right c p [] [] (1) (by change false ≠ true;decide)
  have t5 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact (((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).loop

theorem stop24
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z))
    (v : act M Y true = some (false,true,c.qP))
    (w : act M z true = some (true,true,Y)) : Lost c (box c.qO [] false []) := by
  apply pump c (fun tail => box c.qO (tail) false []) _ []
  intro tail
  have t0 := pushR c o (tail) [] (0) (by change false ≠ true;decide)
  have t1 := left c x (true::tail) [] (0) (by change false ≠ true;decide)
  have t2 := pushR c w (tail) [true] (2) (by change false ≠ true;decide)
  have t3 := pushR c v (true::tail) [] (1) (by change false ≠ true;decide)
  have t4 := pushR c c.cP0 (false::true::tail) [] (0) (by change false ≠ true;decide)
  exact ⟨(false::false::true::tail),((((t0.chain t1).chain t2).chain t3).chain t4)⟩

theorem stop25
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,z))
    (v : act M Y true = some (true,false,c.qP))
    (w : act M z true = some (true,true,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c v [true] [] (1) (by change false ≠ true;decide)
  have t4 := right c p [] [true] (2) (by change false ≠ true;decide)
  have t5 := right c p [] [] (1) (by change false ≠ true;decide)
  have t6 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).loop

include S in
theorem stop26
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z))
    (u : act M X true = some (true,false,X))
    (v : act M Y true = some (true,false,c.qO))
    (w : act M z true = some (false,true,Y)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c v [] [] (1) (by change false ≠ true;decide)
  have t4 := right c o [] [true] (0) (by change false ≠ true;decide)
  have t5 := left c u [true] [] (1) (by change false ≠ true;decide)
  have t6 := left c u [] [true] (2) (by change false ≠ true;decide)
  have t7 := left c x [] [true,true] (0) (by change false ≠ true;decide)
  apply (((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).chain t7).lost
  exact stuck c S.leg.stop rfl

theorem stop27
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,z))
    (w : act M z true = some (false,true,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c p [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

include S in
theorem stop28
    (o : act M c.qO false = some (true,true,X))
    (x : act M X false = some (true,false,z))
    (u : act M X true = some (true,false,Y))
    (v : act M Y true = some (true,false,X))
    (w : act M z true = some (false,false,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := left c w [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c c.cP0 [] [false,true] (0) (by change false ≠ true;decide)
  have t4 := right c o [] [true] (0) (by change false ≠ true;decide)
  have t5 := left c u [true] [] (1) (by change false ≠ true;decide)
  have t6 := left c v [] [true] (2) (by change false ≠ true;decide)
  have t7 := left c x [] [true,true] (0) (by change false ≠ true;decide)
  apply (((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).chain t7).lost
  exact stuck c S.leg.stop rfl

theorem stop29
    (o : act M c.qO false = some (true,false,X))
    (p : act M c.qP true = some (true,false,Y))
    (x : act M X false = some (true,false,c.qA))
    (u : act M X true = some (true,false,c.qO))
    (v : act M Y true = some (true,false,z))
    (w : act M z true = some (false,false,X)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := right c c.cA0 [] [true,true] (0) (by change false ≠ true;decide)
  have t3 := right c c.cA1 [true] [true] (2) (by change false ≠ true;decide)
  have t4 := right c c.cK1 [true,true] [] (1) (by change false ≠ true;decide)
  have t5 := right c c.cP0 [true,true,true] [] (0) (by change false ≠ true;decide)
  have t6 := left c o [false,true,true,true] [] (0) (by change false ≠ true;decide)
  have t7 := left c x [true,true,true] [true] (0) (by change false ≠ true;decide)
  have t8 := right c c.cA1 [true,true] [true,true] (4) (by change false ≠ true;decide)
  have t9 := right c c.cK1 [true,true,true] [true] (2) (by change false ≠ true;decide)
  have t10 := left c p [true,true,true,true] [] (1) (by change false ≠ true;decide)
  have t11 := left c v [true,true,true] [true] (2) (by change false ≠ true;decide)
  have t12 := left c w [true,true] [true,true] (4) (by change false ≠ true;decide)
  have t13 := left c u [true] [false,true,true] (1) (by change false ≠ true;decide)
  have t14 := right c c.cO1 [] [true,false,true,true] (2) (by change false ≠ true;decide)
  have t15 := right c c.cL1 [true] [false,true,true] (1) (by change false ≠ true;decide)
  have t16 := right c c.cF0 [true,true] [true,true] (0) (by change false ≠ true;decide)
  have t17 := left c c.cF1 [false,true,true] [true] (2) (by change false ≠ true;decide)
  have t18 := left c c.cM0 [true,true] [true,true] (0) (by change false ≠ true;decide)
  have t19 := left c c.cG1 [true] [true,true,true] (3) (by change true ≠ false;decide)
  have t20 := left c c.cH1 [] [true,true,true,true] (3) (by change true ≠ false;decide)
  have t21 := right c c.cI0 [] [false,true,true,true,true] (0) (by change false ≠ true;decide)
  apply (((((((((((((((((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).chain t7).chain t8).chain t9).chain t10).chain t11).chain t12).chain t13).chain t14).chain t15).chain t16).chain t17).chain t18).chain t19).chain t20).chain t21).lost
  apply pump c (fun tail => box c.qA [] false (true::true::true::tail)) _ [true]
  intro tail
  have t22 := right c c.cA0 [] (true::true::true::tail) (0) (by change false ≠ true;decide)
  have t23 := right c c.cA1 [true] (true::true::tail) (-1) (by change true ≠ false;decide)
  have t24 := right c c.cK1 [true,true] (true::tail) (-1) (by change true ≠ false;decide)
  have t25 := pushL c p [true,true,true] (tail) (-1) (by change true ≠ false;decide)
  have t26 := pushL c v [true,true] (true::tail) (-1) (by change true ≠ false;decide)
  have t27 := pushL c w [true] (true::true::tail) (-1) (by change true ≠ false;decide)
  have t28 := pushL c u [] (false::true::true::tail) (1) (by change false ≠ true;decide)
  have t29 := pushL c o [] (true::false::true::true::tail) (0) (by change false ≠ true;decide)
  have t30 := pushL c x [] (true::true::false::true::true::tail) (0) (by change false ≠ true;decide)
  exact ⟨(false::true::true::tail),((((((((t22.chain t23).chain t24).chain t25).chain t26).chain t27).chain t28).chain t29).chain t30)⟩

theorem stop30
    (o : act M c.qO false = some (true,false,X))
    (p : act M c.qP true = some (true,false,Y))
    (x : act M X false = some (true,false,c.qA))
    (v : act M Y true = some (true,false,z))
    (w : act M z true = some (true,false,c.qO)) : Lost c (box c.qO [] false []) := by
  have t0 := left c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [] [true] (0) (by change false ≠ true;decide)
  have t2 := right c c.cA0 [] [true,true] (0) (by change false ≠ true;decide)
  have t3 := right c c.cA1 [true] [true] (2) (by change false ≠ true;decide)
  have t4 := right c c.cK1 [true,true] [] (1) (by change false ≠ true;decide)
  have t5 := right c c.cP0 [true,true,true] [] (0) (by change false ≠ true;decide)
  have t6 := left c o [false,true,true,true] [] (0) (by change false ≠ true;decide)
  have t7 := left c x [true,true,true] [true] (0) (by change false ≠ true;decide)
  apply (((((((t0.chain t1).chain t2).chain t3).chain t4).chain t5).chain t6).chain t7).lost
  have t8 := right c c.cA1 [true,true] [true,true] (4) (by change false ≠ true;decide)
  have t9 := right c c.cK1 [true,true,true] [true] (2) (by change false ≠ true;decide)
  have t10 := left c p [true,true,true,true] [] (1) (by change false ≠ true;decide)
  have t11 := left c v [true,true,true] [true] (2) (by change false ≠ true;decide)
  have t12 := left c w [true,true] [true,true] (4) (by change false ≠ true;decide)
  have t13 := right c c.cO1 [true] [true,true,true] (3) (by change true ≠ false;decide)
  have t14 := right c c.cL1 [true,true] [true,true] (4) (by change false ≠ true;decide)
  have t15 := left c c.cF1 [true,true,true] [true] (2) (by change false ≠ true;decide)
  have t16 := right c c.cM1 [true,true] [true,true] (4) (by change false ≠ true;decide)
  have t17 := right c c.cB1 [true,true,true] [true] (2) (by change false ≠ true;decide)
  have t18 := right c c.cB1 [false,true,true,true] [] (1) (by change false ≠ true;decide)
  have t19 := left c c.cB0 [false,false,true,true,true] [] (0) (by change false ≠ true;decide)
  have t20 := left c c.cM0 [false,true,true,true] [] (0) (by change false ≠ true;decide)
  have t21 := left c c.cG0 [true,true,true] [true] (0) (by change false ≠ true;decide)
  have t22 := left c c.cG1 [true,true] [false,true] (1) (by change false ≠ true;decide)
  have t23 := left c c.cH1 [true] [true,false,true] (2) (by change false ≠ true;decide)
  have t24 := right c c.cI1 [] [false,true,false,true] (1) (by change false ≠ true;decide)
  have t25 := right c c.cL0 [true] [true,false,true] (0) (by change false ≠ true;decide)
  have t26 := right c c.cL1 [false,true] [false,true] (1) (by change false ≠ true;decide)
  have t27 := right c c.cF0 [true,false,true] [true] (0) (by change false ≠ true;decide)
  have t28 := left c c.cF1 [false,true,false,true] [] (1) (by change false ≠ true;decide)
  have t29 := left c c.cM0 [true,false,true] [true] (0) (by change false ≠ true;decide)
  have t30 := left c c.cG1 [false,true] [true,true] (4) (by change false ≠ true;decide)
  have t31 := left c c.cH0 [true] [true,true,true] (0) (by change false ≠ true;decide)
  have t32 := left c c.cH1 [] [false,true,true,true] (1) (by change false ≠ true;decide)
  have t33 := right c c.cI0 [] [false,false,true,true,true] (0) (by change false ≠ true;decide)
  have t34 := right c c.cA0 [] [false,true,true,true] (0) (by change false ≠ true;decide)
  have t35 := right c c.cA0 [true] [true,true,true] (0) (by change false ≠ true;decide)
  exact (((((((((((((((((((((((((((t8.chain t9).chain t10).chain t11).chain t12).chain t13).chain t14).chain t15).chain t16).chain t17).chain t18).chain t19).chain t20).chain t21).chain t22).chain t23).chain t24).chain t25).chain t26).chain t27).chain t28).chain t29).chain t30).chain t31).chain t32).chain t33).chain t34).chain t35).loop

theorem stop31
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,c.qK)) : Lost c (box c.qO [] false []) := by
  apply pump c (fun tail => box c.qO (tail) false []) _ []
  intro tail
  have t0 := pushR c o (tail) [] (0) (by change false ≠ true;decide)
  have t1 := left c x (true::tail) [] (0) (by change false ≠ true;decide)
  have t2 := pushR c c.cK1 (tail) [true] (2) (by change false ≠ true;decide)
  have t3 := pushR c p (true::tail) [] (1) (by change false ≠ true;decide)
  have t4 := pushR c c.cP0 (false::true::tail) [] (0) (by change false ≠ true;decide)
  exact ⟨(false::false::true::tail),((((t0.chain t1).chain t2).chain t3).chain t4)⟩

include S in
theorem stop32
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (true,false,X))
    (x : act M X false = some (true,false,c.qK))
    (u : act M X true = some (true,false,z)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c c.cK1 [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c p [true] [] (1) (by change false ≠ true;decide)
  have t4 := left c u [] [true] (2) (by change false ≠ true;decide)
  apply ((((t0.chain t1).chain t2).chain t3).chain t4).lost
  exact stuck c S.leg.stop rfl

theorem stop33
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (true,true,X))
    (x : act M X false = some (true,false,c.qK)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  apply t0.lost
  apply pump c (fun tail => box X (true::tail) false []) _ []
  intro tail
  have t1 := left c x (true::tail) [] (0) (by change false ≠ true;decide)
  have t2 := pushR c c.cK1 (tail) [true] (2) (by change false ≠ true;decide)
  have t3 := pushR c p (true::tail) [] (1) (by change false ≠ true;decide)
  exact ⟨(true::tail),((t1.chain t2).chain t3)⟩

include S in
theorem stop34
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (true,false,Y))
    (x : act M X false = some (true,false,c.qK))
    (v : act M Y true = some (true,false,z)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c c.cK1 [] [true] (2) (by change false ≠ true;decide)
  have t3 := left c p [true] [] (1) (by change false ≠ true;decide)
  have t4 := left c v [] [true] (2) (by change false ≠ true;decide)
  apply ((((t0.chain t1).chain t2).chain t3).chain t4).lost
  exact stuck c S.leg.stop rfl

theorem stop35
    (o : act M c.qO false = some (true,true,X))
    (p : act M c.qP true = some (false,true,c.qP))
    (x : act M X false = some (true,false,c.qP)) : Lost c (box c.qO [] false []) := by
  have t0 := right c o [] [] (0) (by change false ≠ true;decide)
  have t1 := left c x [true] [] (0) (by change false ≠ true;decide)
  have t2 := right c p [] [true] (2) (by change false ≠ true;decide)
  have t3 := right c p [] [] (1) (by change false ≠ true;decide)
  have t4 := right c c.cP0 [] [] (0) (by change false ≠ true;decide)
  exact ((((t0.chain t1).chain t2).chain t3).chain t4).loop

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.stop19
#print axioms Goldbach18F12.Clean34.Low41.stop35
