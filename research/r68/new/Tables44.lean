import Shift44

/-! The direct two-step return on M11 needs seventeen labels. A four-step
detour uses one more label, whose zero action doubles as part of the
write-back. State E on zero then remains free. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Goldbach18.Clean44

def board17 : Machine 17 := fun q =>
  match q.val with
  |  0 => (some (true,true,0),some (true,true,10))  -- A
  |  1 => (some (false,false,12),some (false,true,1))  -- B
  |  2 => (some (false,false,15),some (true,false,2))  -- C
  |  3 => (some (false,false,16),some (false,true,16))  -- D
  |  4 => (some (true,false,4),some (false,false,9))  -- E
  |  5 => (some (false,true,5),some (true,false,12))  -- F
  |  6 => (some (false,false,6),some (true,false,7))  -- G
  |  7 => (some (false,false,7),some (false,false,8))  -- H
  |  8 => (some (false,true,0),some (true,true,11))  -- I
  |  9 => (some (true,false,15),some (true,false,9))  -- J
  | 10 => (some (true,true,13),some (true,true,15))  -- K
  | 11 => (some (false,true,11),some (true,true,5))  -- L
  | 12 => (some (true,false,6),some (true,true,1))  -- M
  | 13 => (some (false,true,13),some (false,true,1))  -- N
  | 14 => (some (false,true,3),some (true,true,12))  -- O
  | 15 => (some (false,true,14),some (true,false,2))  -- P
  |  _ => (some (true,false,4),some (true,true,16))  -- Q

def ctl17 : Shift (board17) where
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

theorem turn17 : (ctl17).turns 4 := by
  intro l r
  rfl

theorem rules17 : pairRules (board17) 14 :=
  (ctl17).updates (turn17)

def board18 (e : Option (Move 18)) : Machine 18 := fun q =>
  match q.val with
  |  0 => (some (true,true,0),some (true,true,10))  -- A
  |  1 => (some (false,false,12),some (false,true,1))  -- B
  |  2 => (some (false,false,15),some (true,false,2))  -- C
  |  3 => (some (false,false,17),some (false,true,16))  -- D
  |  4 => (e,some (false,false,9))  -- E
  |  5 => (some (false,true,5),some (true,false,12))  -- F
  |  6 => (some (false,false,6),some (true,false,7))  -- G
  |  7 => (some (false,false,7),some (false,false,8))  -- H
  |  8 => (some (false,true,0),some (true,true,11))  -- I
  |  9 => (some (true,false,15),some (true,false,9))  -- J
  | 10 => (some (true,true,13),some (true,true,15))  -- K
  | 11 => (some (false,true,11),some (true,true,5))  -- L
  | 12 => (some (true,false,6),some (false,true,17))  -- M
  | 13 => (some (false,true,13),some (false,true,1))  -- N
  | 14 => (some (false,true,3),some (true,true,12))  -- O
  | 15 => (some (false,true,14),some (true,false,2))  -- P
  | 16 => (some (true,false,4),some (true,true,16))  -- Q
  |  _ => (some (true,false,16),some (true,false,10))  -- R

def ctl18 (e : Option (Move 18)) : Shift (board18 e) where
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
  join := fun _ _ => ⟨4,rfl⟩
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

theorem turn18 (e : Option (Move 18)) : (ctl18 e).turns 4 := by
  intro l r
  rfl

theorem rules18 (e : Option (Move 18)) : pairRules (board18 e) 14 :=
  (ctl18 e).updates (turn18 e)

def candidate : Machine 18 := board18 (some (true,true,0))

theorem rules : pairRules candidate 14 := rules18 _

end Goldbach18.Clean44
#print axioms Goldbach18.Clean44.rules17
#print axioms Goldbach18.Clean44.rules18
#print axioms Goldbach18.Clean44.rules
