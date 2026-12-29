import PivotPath16

/-! Exactness of the graph bound, without any assertion of global search. -/
namespace TM16.Pivot.Sharp
open ZeroStart

/-- For the local graph hypotheses only, 17 states suffice. We use the
vacated name C for X and place the entry port at M. -/
def marks : Labels (Fin 17) := ⟨1,2,12,5,6,7,8,10,11,12,13⟩

def program : Rules (Fin 17) := fun s b =>
  match s.val, b with
  | 0, false => some (false,false,16)
  | 0, true => some (true,true,2)
  | 2, false => some (false,false,12)
  | 3, false => some (false,true,0)
  | _, _ => (Glory.prog (Glory.label s) b).map (compile Glory.number)

theorem witness :
    Direct program marks Glory.code 3 0 ∧ turns program Glory.code.w 0 ∧
    ReturnGraph program 3 15 16 4 9 14 := by
  refine ⟨⟨?_,rfl,⟨false,rfl⟩,rfl,rfl⟩,?_,?_⟩
  · constructor <;> rfl
  · exact ⟨2,[],false,false,16,rfl,false,false,4,rfl,by change (-2 : Int) < -1; decide⟩
  · exact ⟨by decide,⟨true,false,rfl⟩,⟨true,true,rfl⟩,
      ⟨false,false,rfl⟩,⟨false,false,rfl⟩,⟨false,false,rfl⟩,⟨false,true,rfl⟩,
      ⟨false,true,rfl⟩,⟨false,true,rfl⟩,by decide,⟨false,rfl⟩⟩

/-- The actual 16-state submachine has every required return arc and
a halt, sacrificing just the separation of E0 and J0. -/
theorem collapsed :
    Direct Short.program Short.marks Short.code 2 15 ∧ turns Short.program Short.code.w 15 ∧
    Short.program 2 true ≠ none ∧
    Arc Short.program 13 false 14 ∧ Arc Short.program 13 true 13 ∧
    Arc Short.program 14 false 3 ∧ Arc Short.program 14 true 12 ∧
    Arc Short.program 3 false 3 ∧ Arc Short.program 3 true 13 ∧
    Short.program 12 false = none :=
  ⟨Short.direct,Short.restart,by decide,⟨true,false,rfl⟩,⟨true,true,rfl⟩,
      ⟨false,false,rfl⟩,⟨false,false,rfl⟩,⟨false,true,rfl⟩,⟨false,true,rfl⟩,rfl⟩
end TM16.Pivot.Sharp
#print axioms TM16.Pivot.Sharp.witness
#print axioms TM16.Pivot.Sharp.collapsed
