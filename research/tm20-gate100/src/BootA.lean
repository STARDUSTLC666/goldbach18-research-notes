import Gate
/-! Boot certificates. Each leaf either reaches a missing transition
or exhibits an invariant family of zipper configurations. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
namespace TM19.Gate
open ZeroStart S

theorem f0Z (z u : Slot) : Bound (g0 z u) Z := by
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
  · exact brief 17 (by decide) rfl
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
  · exact brief 17 (by decide) rfl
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
  · exact brief 18 (by decide) rfl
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
  · exact brief 73 (by decide) rfl
  · exact brief 1 (by decide) rfl
  · exact right 0 0 Z [] [] [] [true] (by decide) rfl (fun _ => rfl)

theorem all0 (z u : Slot) (q : S) : Bound (g0 z u) q := by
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
  · exact brief 16 (by decide) rfl
  · exact brief 0 (by decide) rfl
  · exact f0Z z u

theorem all1 (u : Slot) (q : S) : Bound (g1 u) q := by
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
  · exact brief 16 (by decide) rfl
  · exact brief 0 (by decide) rfl
  · exact brief 14 (by decide) rfl

theorem f2X (x u : Slot) : Bound (g2 x u) X := by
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
  · exact brief 17 (by decide) rfl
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
  · exact brief 17 (by decide) rfl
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
  · exact brief 18 (by decide) rfl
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
  · exact brief 73 (by decide) rfl

theorem all2 (x u : Slot) (q : S) : Bound (g2 x u) q := by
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
  · exact f2X x u
  · exact brief 0 (by decide) rfl
  · exact brief 16 (by decide) rfl

theorem all3 (u : Slot) (q : S) : Bound (g3 u) q := by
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
  · exact brief 14 (by decide) rfl
  · exact brief 0 (by decide) rfl
  · exact brief 16 (by decide) rfl
end TM19.Gate
#print axioms TM19.Gate.all0
#print axioms TM19.Gate.all1
#print axioms TM19.Gate.all2
#print axioms TM19.Gate.all3
