import Control68
/-! The weaker halt condition in Route68.minimum attains its bound.
The resulting tape has an unwanted 1 two cells left of the head.
The role assignments follow the R44 controller in Tables44. -/
set_option autoImplicit false
namespace Goldbach18.Route68
open Clean44

def example18 : Machine 18 := fun s =>
  match s.val with
  | 3 => (some (false,false,16),some (false,true,16))
  | 4 => (some (true,false,4),some (false,false,9))
  | 17 => (none,some (false,true,1))
  | _ => model 17 s

def ctl : Shift (example18) where
  qA := 0
  qB := 1
  qF := 5
  qG := 6
  qH := 7
  qI := 8
  qK := 10
  qL := 11
  qM := 12
  qN := 13
  qO := 14
  qX := 15
  cA0 := rfl
  cA1 := rfl
  cB0 := rfl
  cB1 := rfl
  cF0 := rfl
  cF1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cK0 := rfl
  cK1 := rfl
  cL0 := rfl
  cL1 := rfl
  cM0 := rfl
  cN0 := rfl
  cN1 := rfl
  cO1 := rfl
  cX0 := rfl
  join := fun _ _ => ⟨2,rfl⟩
  z := 2
  xleft := rfl
  zleft := rfl
  zback := rfl
  u := 3
  v := 16
  w := 4
  y := 9
  o0 := rfl
  u1 := rfl
  v0 := rfl
  v1 := rfl
  w1 := rfl
  y0 := rfl
  y1 := rfl

theorem turn : (ctl).turns 4 := by
  intro l r
  rfl

theorem rules : pairRules (example18) 14 :=
  (ctl).updates (turn)

theorem unit (q : ℕ) : ∃ y, run example18 (pair 14 1 q) 2=some y ∧
    step example18 y=none ∧ y.2 (-2)=true := by
  have path : Go example18 2 (pairTape 14 1 q [] [])
      (R 17 [true,true,false] (false::one (q+1) [false])) := rfl
  have reach := iterate_sound path
  rw [view_pairTape allZero_nil allZero_nil] at reach
  exact ⟨_,reach,rfl,rfl⟩

theorem sharp : ∃ (M : Machine 18) (c : Wires M), pairRules M c.qO ∧ Stops M c.qO := by
  obtain ⟨y,r,h,_⟩ := unit 6
  exact ⟨example18,wires ctl,rules,2,y,r,h⟩

end Goldbach18.Route68
#print axioms Goldbach18.Route68.rules
#print axioms Goldbach18.Route68.unit
#print axioms Goldbach18.Route68.sharp
