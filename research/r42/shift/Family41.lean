import Shift41
/-! A family with 19 states satisfying every transition on a supplied pair.
Blank-tape reachability is a separate condition. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Mirror41

def order (b : Bool) (x y : Move 19) : Row 19 :=
  if b then (some y,some x) else (some x,some y)

def machine (i j : Bool) (r : Fin 4) : Machine 19 := fun s =>
  match s.val with
  | 0 => order i (true,true,8) (true,true,0)
  | 1 => order false (j,false,2) (true,true,14)
  | 2 => order false (!j,false,2) (i,false,3)
  | 3 => order false (!i,false,4) (!i,false,3)
  | 4 => order false (false,true,0) (false,true,5)
  | 5 => order i (true,true,6) (true,true,5)
  | 6 => order j (true,false,1) (false,true,6)
  | 7 => order false (false,false,1) (false,true,7)
  | 8 => order j (true,true,10) (false,false,13)
  | 9 => order j (false,true,7) (false,true,9)
  | 10 => order false (false,true,12) (true,false,11)
  | 11 => order false (false,false,10) (true,false,11)
  | 12 => order false (false,true,15) (false,true,1)
  | 13 => order false (true,true,9) (false,true,13)
  | 14 => (none,some (false,true,7))
  | 15 => order false (false,false,if r.val < 2 then 16 else 17) (false,true,16)
  | 16 => order false (true,false,17) (true,true,16)
  | 17 => order false (r.val != 0,false,if r.val % 2 = 0 then 16 else 17) (false,false,18)
  | _ => order false (true,false,10) (true,false,18)

def ctl (i j : Bool) (r : Fin 4) : Shift (machine i j r) where
  bi := i
  bj := j
  qA := 0
  qB := 7
  qC := 14
  qF := 6
  qG := 2
  qH := 3
  qI := 4
  qK := 8
  qL := 5
  qM := 1
  qN := 9
  qY := 13
  qO := 12
  qX := 10
  cO1 := rfl
  cM1 := rfl
  cM0 := rfl
  cC1 := rfl
  cB1 := rfl
  cB0 := rfl
  cG0 := rfl
  cG1 := rfl
  cH1 := rfl
  cH0 := rfl
  cI1 := rfl
  cI0 := rfl
  cL1 := by cases i <;> rfl
  cL0 := by cases i <;> rfl
  cF1 := by cases j <;> rfl
  cF0 := by cases j <;> rfl
  cA1 := by cases i <;> rfl
  cA0 := by cases i <;> rfl
  cK1 := by cases j <;> rfl
  cY1 := rfl
  cY0 := rfl
  cK0 := by cases j <;> rfl
  cN1 := by cases j <;> rfl
  cN0 := by cases j <;> rfl
  cX0 := rfl
  z := 11
  xleft := rfl
  zleft := rfl
  zback := rfl
  u := 15
  v := 16
  w := 17
  y := 18
  o0 := rfl
  u1 := rfl
  v0 := rfl
  v1 := rfl
  w1 := rfl
  y0 := rfl
  y1 := rfl

def delay (r : Fin 4) : ℕ := if r = 0 then 6 else 4

theorem route (i j : Bool) (r : Fin 4) : (ctl i j r).turns (delay r) := by
  intro a b
  fin_cases r <;> rfl

theorem rules (i j : Bool) (r : Fin 4) : pairRules (machine i j r) 12 :=
  (ctl i j r).updates (route i j r)

theorem boundary (i j : Bool) (r : Fin 4) (q : ℕ) :
    run (machine i j r) (pair 12 1 q) 2 = some (output 14 (q + 1)) :=
  two_step (m := 1) (ctl i j r).cO1 (ctl i j r).cM1 q

theorem halt (i j : Bool) (r : Fin 4) (n : ℕ) :
    step (machine i j r) (output 14 n) = none := output_halt rfl n

end Goldbach18.Mirror41
#print axioms Goldbach18.Mirror41.rules
#print axioms Goldbach18.Mirror41.boundary
#print axioms Goldbach18.Mirror41.halt
