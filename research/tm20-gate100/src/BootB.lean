import Gate
/-! Boot certificates. Each leaf either reaches a missing transition
or exhibits an invariant family of zipper configurations. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
namespace TM19.Gate
open ZeroStart S

theorem f4Xs18 (z : Slot) : Bound (g4 (some (false,false,Z)) z) X := by
  rcases z with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 15 (by decide) rfl
  · exact right 5 0 N [] [] [true,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 7 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [true,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [true,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 5 0 N [] [] [true,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 17 6 Q [false,false] [false,true] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 J [] [] [false,false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 1 Z [] [false] [false] [false,false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 0 Z [] [false] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 5 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 3 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 5 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 1 Z [] [false,false] [] [] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 3 0 Z [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact right 7 6 Q [false,false] [false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 27 (by decide) rfl
  · exact brief 33 (by decide) rfl
  · exact right 8 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 39 (by decide) rfl
  · exact brief 37 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 15 (by decide) rfl
  · exact brief 13 (by decide) rfl
  · exact right 9 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 1 Z [] [false] [false] [false,true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 0 Z [] [false] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 35 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 10 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 J [] [] [false,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact right 3 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 5 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 19 (by decide) rfl
  · exact brief 2 (by decide) rfl
  · exact right 3 0 Z [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)

theorem f4Xs37 (z : Slot) : Bound (g4 (some (false,true,Z)) z) X := by
  rcases z with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 6 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 10 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 2 1 X [] [false,false] [] [] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 2 0 Z [] [false] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 5 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 2 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 5 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 0 1 X [] [] [] [false,false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 1 0 Z [] [] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact right 3 6 J [] [false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 27 (by decide) rfl
  · exact brief 33 (by decide) rfl
  · exact right 8 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 39 (by decide) rfl
  · exact brief 37 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 15 (by decide) rfl
  · exact brief 13 (by decide) rfl
  · exact right 4 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 19 (by decide) rfl
  · exact brief 2 (by decide) rfl
  · exact left 2 0 Z [] [false] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 35 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 10 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 F [] [] [false,true,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [true,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact right 2 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 5 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 0 1 X [] [] [] [true,false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 1 0 Z [] [] [false] [true] (by decide) rfl (fun _ => rfl)

theorem f4Xs56 (z : Slot) : Bound (g4 (some (true,false,Z)) z) X := by
  rcases z with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 16 (by decide) rfl
  · exact brief 38 (by decide) rfl
  · exact brief 34 (by decide) rfl
  · exact right 3 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 54 (by decide) rfl
  · exact brief 68 (by decide) rfl
  · exact brief 32 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact right 2 6 J [] [false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 74 (by decide) rfl
  · exact brief 28 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 56 (by decide) rfl
  · exact brief 32 (by decide) rfl
  · exact brief 20 (by decide) rfl
  · exact right 5 6 J [] [false,false,false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 1 Z [] [false] [true] [true,false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 0 Z [] [false] [true] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 5 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 36 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 38 (by decide) rfl
  · exact right 9 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 4 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 34 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 6 (by decide) rfl
  · exact right 1 2 Z [] [false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 3 (by decide) rfl
  · exact left 1 1 Z [] [false,true] [] [] (by decide) rfl (fun _ => rfl)
  · exact brief 18 (by decide) rfl
  · exact brief 74 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact brief 10 (by decide) rfl
  · exact brief 28 (by decide) rfl
  · exact brief 24 (by decide) rfl
  · exact right 9 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 74 (by decide) rfl
  · exact brief 76 (by decide) rfl
  · exact brief 74 (by decide) rfl
  · exact brief 56 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 14 (by decide) rfl
  · exact brief 12 (by decide) rfl
  · exact left 1 1 Z [] [false] [true] [true,true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 0 Z [] [false] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact right 5 0 N [] [] [false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 72 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact brief 26 (by decide) rfl
  · exact right 11 0 N [] [] [true,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 11 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 17 (by decide) rfl
  · exact brief 20 (by decide) rfl
  · exact right 4 0 F [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 70 (by decide) rfl
  · exact brief 72 (by decide) rfl
  · exact brief 72 (by decide) rfl
  · exact brief 6 (by decide) rfl
  · exact right 1 2 Z [] [false,true] [] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 3 (by decide) rfl
  · exact brief 20 (by decide) rfl
  · exact brief 74 (by decide) rfl

theorem f4Xs75 (z : Slot) : Bound (g4 (some (true,true,Z)) z) X := by
  rcases z with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 14 (by decide) rfl
  · exact right 5 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 36 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 38 (by decide) rfl
  · exact right 10 0 N [] [] [true,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 4 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 34 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 6 (by decide) rfl
  · exact right 1 2 Z [true] [] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 3 (by decide) rfl
  · exact brief 4 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact brief 19 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 26 (by decide) rfl
  · exact right 5 0 J [] [] [false,false,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [false,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 19 (by decide) rfl
  · exact right 2 0 N [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 24 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact right 13 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 0 1 X [] [] [] [false,true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 1 0 Z [] [] [true] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 6 0 N [] [] [false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 73 (by decide) rfl
  · exact brief 7 (by decide) rfl
  · exact brief 75 (by decide) rfl
  · exact brief 69 (by decide) rfl
  · exact right 10 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 7 (by decide) rfl
  · exact brief 15 (by decide) rfl
  · exact right 5 0 F [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 7 (by decide) rfl
  · exact brief 4 (by decide) rfl
  · exact brief 21 (by decide) rfl
  · exact brief 4 (by decide) rfl
  · exact brief 19 (by decide) rfl
  · exact brief 159 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 71 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact right 2 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 12 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 F [] [] [false,true,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [true,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 159 (by decide) rfl
  · exact right 2 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 5 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact right 0 1 X [] [] [] [true,true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 1 0 Z [] [] [true] [true] (by decide) rfl (fun _ => rfl)

theorem f4X (x z : Slot) : Bound (g4 x z) X := by
  rcases x with _|⟨p,d,s⟩
  · exact brief 0 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 14 (by decide) rfl
  · exact right 3 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 5 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 3 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 13 (by decide) rfl
  · exact right 9 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 0 X [] [false] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 1 (by decide) rfl
  · exact f4Xs18 z
  · exact brief 14 (by decide) rfl
  · exact right 3 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 F [] [] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 J [] [] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 1 0 N [] [] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 13 (by decide) rfl
  · exact right 4 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 0 0 X [] [] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 1 (by decide) rfl
  · exact f4Xs37 z
  · exact brief 36 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact right 2 6 J [] [false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 26 (by decide) rfl
  · exact brief 32 (by decide) rfl
  · exact right 7 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 36 (by decide) rfl
  · exact brief 38 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 72 (by decide) rfl
  · exact brief 14 (by decide) rfl
  · exact brief 12 (by decide) rfl
  · exact right 3 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 0 X [] [false] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 1 (by decide) rfl
  · exact f4Xs56 z
  · exact brief 24 (by decide) rfl
  · exact right 3 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 34 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 F [] [] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 J [] [] [true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 N [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 24 (by decide) rfl
  · exact right 1 0 N [] [] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 7 (by decide) rfl
  · exact brief 4 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 0 0 X [] [] [] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 1 (by decide) rfl
  · exact f4Xs75 z

theorem f4Zs16 (x : Slot) : Bound (g4 x (some (false,false,X))) Z := by
  rcases x with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 15 (by decide) rfl
  · exact right 5 0 N [] [] [true,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 7 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [true,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [true,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 5 0 N [] [] [true,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 17 6 Q [false,false] [false,true] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 J [] [] [false,false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 0 X [] [false] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 1 X [] [false] [false] [false,false] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 5 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 3 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 5 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 X [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 1 X [] [false,false] [] [] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact right 7 6 Q [false,false] [false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 27 (by decide) rfl
  · exact brief 33 (by decide) rfl
  · exact right 8 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 39 (by decide) rfl
  · exact brief 37 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 15 (by decide) rfl
  · exact brief 13 (by decide) rfl
  · exact right 9 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 0 X [] [false] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 1 X [] [false] [false] [false,true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 35 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 10 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 J [] [] [false,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact right 3 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 5 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 X [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact brief 4 (by decide) rfl

theorem f4Zs35 (x : Slot) : Bound (g4 x (some (false,true,X))) Z := by
  rcases x with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 6 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 10 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 2 0 X [] [false] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 2 1 Z [] [false,false] [] [] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 5 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 8 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 2 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 5 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 X [] [] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 0 1 Z [] [] [] [false,false] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact right 3 6 J [] [false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 27 (by decide) rfl
  · exact brief 33 (by decide) rfl
  · exact right 8 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 37 (by decide) rfl
  · exact brief 39 (by decide) rfl
  · exact brief 37 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 15 (by decide) rfl
  · exact brief 13 (by decide) rfl
  · exact right 4 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact left 2 0 X [] [false] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact brief 4 (by decide) rfl
  · exact brief 25 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 35 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 10 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 F [] [] [false,true,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [true,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact right 2 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 5 (by decide) rfl
  · exact right 7 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 X [] [] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 0 1 Z [] [] [] [true,false] (by decide) rfl (fun _ => rfl)

theorem f4Zs54 (x : Slot) : Bound (g4 x (some (true,false,X))) Z := by
  rcases x with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 16 (by decide) rfl
  · exact brief 38 (by decide) rfl
  · exact brief 34 (by decide) rfl
  · exact right 3 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 54 (by decide) rfl
  · exact brief 68 (by decide) rfl
  · exact brief 32 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact right 2 6 J [] [false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 74 (by decide) rfl
  · exact brief 28 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 56 (by decide) rfl
  · exact brief 32 (by decide) rfl
  · exact brief 20 (by decide) rfl
  · exact right 5 6 J [] [false,false,false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact left 1 0 X [] [false] [true] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 1 X [] [false] [true] [true,false] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 5 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 36 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 38 (by decide) rfl
  · exact right 9 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 4 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 34 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 6 (by decide) rfl
  · exact right 9 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 3 (by decide) rfl
  · exact left 1 2 X [] [false,true] [] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 18 (by decide) rfl
  · exact brief 74 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact brief 10 (by decide) rfl
  · exact brief 28 (by decide) rfl
  · exact brief 24 (by decide) rfl
  · exact right 9 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 74 (by decide) rfl
  · exact brief 76 (by decide) rfl
  · exact brief 74 (by decide) rfl
  · exact brief 56 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 14 (by decide) rfl
  · exact brief 12 (by decide) rfl
  · exact left 1 0 X [] [false] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact left 1 1 X [] [false] [true] [true,true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact right 5 0 N [] [] [false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 72 (by decide) rfl
  · exact brief 17 (by decide) rfl
  · exact brief 26 (by decide) rfl
  · exact right 11 0 N [] [] [true,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 11 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 17 (by decide) rfl
  · exact brief 20 (by decide) rfl
  · exact right 4 0 F [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 70 (by decide) rfl
  · exact brief 72 (by decide) rfl
  · exact brief 72 (by decide) rfl
  · exact brief 6 (by decide) rfl
  · exact brief 28 (by decide) rfl
  · exact brief 3 (by decide) rfl
  · exact brief 20 (by decide) rfl
  · exact brief 74 (by decide) rfl

theorem f4Zs73 (x : Slot) : Bound (g4 x (some (true,true,X))) Z := by
  rcases x with _|⟨p,d,s⟩
  · exact brief 1 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 14 (by decide) rfl
  · exact right 5 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 36 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 38 (by decide) rfl
  · exact right 10 0 N [] [] [true,false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 16 (by decide) rfl
  · exact right 4 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 34 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 6 (by decide) rfl
  · exact right 10 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 3 (by decide) rfl
  · exact brief 5 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact brief 19 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 26 (by decide) rfl
  · exact right 5 0 J [] [] [false,false,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [false,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 19 (by decide) rfl
  · exact right 2 0 N [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 24 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact right 13 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 X [] [] [true] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 0 1 Z [] [] [] [false,true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 6 0 N [] [] [false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 73 (by decide) rfl
  · exact brief 7 (by decide) rfl
  · exact brief 75 (by decide) rfl
  · exact brief 69 (by decide) rfl
  · exact right 10 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 7 (by decide) rfl
  · exact brief 15 (by decide) rfl
  · exact right 5 0 F [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 25 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 73 (by decide) rfl
  · exact brief 7 (by decide) rfl
  · exact brief 4 (by decide) rfl
  · exact brief 21 (by decide) rfl
  · exact brief 61 (by decide) rfl
  · exact brief 19 (by decide) rfl
  · exact brief 159 (by decide) rfl
  · exact right 4 0 N [] [] [false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 71 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact right 2 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 12 0 N [] [] [false,false,true,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 F [] [] [false,true,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 J [] [] [true,true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [false,true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 159 (by decide) rfl
  · exact right 2 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 8 (by decide) rfl
  · exact brief 5 (by decide) rfl
  · exact brief 18 (by decide) rfl
  · exact right 1 0 X [] [] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 2 (by decide) rfl
  · exact right 0 1 Z [] [] [] [true,true] (by decide) rfl (fun _ => rfl)

theorem f4Z (x z : Slot) : Bound (g4 x z) Z := by
  rcases z with _|⟨p,d,s⟩
  · exact brief 0 (by decide) rfl
  cases p <;> cases d <;> cases s
  · exact brief 14 (by decide) rfl
  · exact right 3 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 5 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 F [] [] [true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 3 0 N [] [] [true,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 13 (by decide) rfl
  · exact right 9 6 Q [false,false] [false,true] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 J [] [] [false,false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact f4Zs16 x
  · exact brief 1 (by decide) rfl
  · exact left 1 0 Z [] [false] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 3 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 15 (by decide) rfl
  · exact right 4 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 F [] [] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 7 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [false,false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 J [] [] [false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 1 0 N [] [] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 13 (by decide) rfl
  · exact right 4 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact f4Zs35 x
  · exact brief 1 (by decide) rfl
  · exact right 0 0 Z [] [] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 36 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact brief 16 (by decide) rfl
  · exact right 2 6 J [] [false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 26 (by decide) rfl
  · exact brief 32 (by decide) rfl
  · exact right 7 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact brief 36 (by decide) rfl
  · exact brief 38 (by decide) rfl
  · exact brief 36 (by decide) rfl
  · exact brief 72 (by decide) rfl
  · exact brief 14 (by decide) rfl
  · exact brief 12 (by decide) rfl
  · exact right 3 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact f4Zs54 x
  · exact brief 1 (by decide) rfl
  · exact left 1 0 Z [] [false] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 24 (by decide) rfl
  · exact right 3 0 N [] [] [false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 34 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 F [] [] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 9 0 N [] [] [false,false,true,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 F [] [] [false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 4 0 N [] [] [false,false,false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 J [] [] [true] [false] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 N [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact right 2 0 F [] [] [false,true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 24 (by decide) rfl
  · exact right 1 0 N [] [] [true] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 7 (by decide) rfl
  · exact brief 4 (by decide) rfl
  · exact right 6 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact f4Zs73 x
  · exact brief 1 (by decide) rfl
  · exact right 0 0 Z [] [] [] [true] (by decide) rfl (fun _ => rfl)

theorem all4 (x z : Slot) (q : S) : Bound (g4 x z) q := by
  cases q
  · exact brief 13 (by decide) rfl
  · exact right 2 0 N [] [] [false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 14 (by decide) rfl
  · exact right 3 0 J [] [] [false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact right 0 0 F [] [] [] [true] (by decide) rfl (fun _ => rfl)
  · exact right 6 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 N [] [] [false,false,true,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 3 0 N [] [] [false,false,false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 0 0 J [] [] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 N [] [] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact right 1 0 F [] [] [false] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 13 (by decide) rfl
  · exact right 0 0 N [] [] [] [true] (by decide) rfl (fun _ => rfl)
  · exact brief 12 (by decide) rfl
  · exact right 3 6 J [] [false,false,false,true] [] [false] (by decide) rfl (fun _ => rfl)
  · exact right 5 0 J [] [] [false,false,false] [false] (by decide) rfl (fun _ => rfl)
  · exact f4X x z
  · exact brief 0 (by decide) rfl
  · exact f4Z x z
end TM19.Gate
#print axioms TM19.Gate.all4
