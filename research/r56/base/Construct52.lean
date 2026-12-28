import Write45
/-! Full twenty-state table in the original Gate45 orientation.
The new state T serves both the blank launch and the M1 return. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Goldbach18.Gate45

def board20 : Machine 20 := fun a =>
  match a.val with
  |  0 => (some (true,true,0),some (true,true,10))  -- A
  |  1 => (some (false,false,12),some (false,true,1))  -- B
  |  2 => (some (false,false,15),some (true,false,2))  -- C
  |  3 => (some (false,false,17),some (false,true,16))  -- D
  |  4 => (some (true,true,12),some (false,false,9))  -- E
  |  5 => (some (false,true,5),some (true,false,12))  -- F
  |  6 => (some (false,false,6),some (true,false,7))  -- G
  |  7 => (some (false,false,7),some (false,false,8))  -- H
  |  8 => (some (false,true,0),some (true,true,11))  -- I
  |  9 => (some (true,false,15),some (true,false,9))  -- J
  | 10 => (some (true,true,13),some (true,true,15))  -- K
  | 11 => (some (false,true,11),some (true,true,5))  -- L
  | 12 => (some (true,false,6),some (false,true,19))  -- M
  | 13 => (some (false,true,13),some (false,true,1))  -- N
  | 14 => (some (false,true,3),some (false,true,17))  -- O
  | 15 => (some (false,true,14),some (true,false,2))  -- P
  | 16 => (some (true,false,4),some (true,true,16))  -- Q
  | 17 => (some (true,false,16),some (true,true,18))  -- R
  | 18 => (none,some (false,false,14))  -- S
  |  _ => (some (true,true,4),some (true,false,10))  -- T

def ctl20 : Shift board20 where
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
  enter := fun _ _ => ⟨11,by decide,rfl⟩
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


theorem turn20 : ctl20.turns 4 := by
  intro l r
  rfl

theorem rules20 : pairRules board20 14 := ctl20.updates turn20

theorem unit20 (q : ℕ) : run board20 (pair 14 1 q) 2 = some (output 18 (q+1)) :=
  two_step (e:=14) (m:=17) rfl rfl q

theorem launch20 : run board20 (blank 16) 35 = some (pair 14 2 2) := by
  have h : Go board20 35 (vacant 16) (pairTape 14 2 2 [false] []) := rfl
  have a := iterate_sound h
  rw [view_vacant,view_pairTape (allZero_cons allZero_nil) allZero_nil] at a
  exact a

theorem spec20 : Spec board20 16 14 18 where
  sep := by decide
  boot := ⟨35,by decide,launch20⟩
  rules := rules20
  boundary := fun q _ => ⟨2,by decide,unit20 q⟩
  halt := output_halt rfl

end Goldbach18.Gate45
#print axioms Goldbach18.Gate45.rules20
#print axioms Goldbach18.Gate45.unit20
#print axioms Goldbach18.Gate45.launch20
#print axioms Goldbach18.Gate45.spec20
