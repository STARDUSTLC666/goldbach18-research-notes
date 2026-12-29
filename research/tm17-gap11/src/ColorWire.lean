import ColorCore
/-! R82. An explicit binary eleven-state realization for every choice of symbols.
The two transitions of state D can be assigned arbitrarily. -/
set_option autoImplicit false
namespace TM17.ColorCore

def tags : Labels 11 := ⟨0,1,2,3,4,5,6,7,8,9,10⟩

def row (bit : Bool) (yes no : Move 11) : Row 11 :=
  if bit then (some no, some yes) else (some yes, some no)

def wire (c : Code) (d : Row 11) : Machine 11
  | 0 => row c.x (c.u,true,0) (c.u,true,7)
  | 1 => row c.r (c.g,true,1) ((!c.r),false,9)
  | 2 => d
  | 3 => row c.y (c.g,true,3) (c.r,false,9)
  | 4 => row c.g (c.y,false,4) ((!c.x),false,5)
  | 5 => row c.u (c.x,false,6) (c.x,false,5)
  | 6 => row c.u (c.u,true,8) ((!c.u),true,0)
  | 7 => row c.y ((!c.g),true,10) (c.z,true,2)
  | 8 => row c.x ((!c.u),true,8) ((!c.g),true,3)
  | 9 => row c.g ((!c.y),false,4) ((!c.g),true,1)
  | _ => row c.y (c.g,true,10) (c.g,true,1)

theorem wire_rules (c : Code) (d : Row 11) : Rules c tags (wire c d) := by
  rcases c with ⟨u,r,x,y,g,z⟩
  constructor
  · cases x <;> rfl
  · cases x <;> rfl
  · cases u <;> rfl
  · cases u <;> rfl
  · cases u <;> rfl
  · cases u <;> rfl
  · cases x <;> rfl
  · cases x <;> rfl
  · cases g <;> rfl
  · cases g <;> rfl
  · cases y <;> rfl
  · cases y <;> rfl
  · cases g <;> rfl
  · cases g <;> rfl
  · cases r <;> rfl
  · cases r <;> rfl
  · cases y <;> rfl
  · cases y <;> rfl
  · cases y <;> rfl
  · cases y <;> rfl

theorem wire_run {n : ℕ} (hn : 2 ≤ n) (c : Code) (d : Row 11) (l r : Bits) :
    Split.Marker n (Split.mark n) ∧
    Go (wire c d) (Split.testTime n) (trial c tags (n-2) 0 l r)
      (gate c tags n (Split.mark n) l r) :=
  test (wire_rules c d) hn l r

end TM17.ColorCore
#print axioms TM17.ColorCore.wire_run
