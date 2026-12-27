import ShiftFamilyBlank41
import ShiftLitBoot41

/-! Counterexamples to dropping the short-turn hypothesis from
`Shift.no_blank_turn`. Change just the write symbol at u0. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Goldbach18.Mirror41.Lit

def table (i : Bool) (r : Fin 4) : Machine 19 := fun x =>
  if x = 15 then (some (true,false,if r.val < 2 then 16 else 17),some (false,true,16))
  else machine i false r x

theorem only_u0 (i : Bool) (r : Fin 4) (x : Fin 19) (b : Bool) :
    act (table i r) x b =
      if x = 15 ∧ b = false then some (true,false,if r.val < 2 then 16 else 17)
      else act (machine i false r) x b := by
  by_cases h : x = 15
  · subst x; cases b <;> rfl
  simp [act,table,h]

def shift (i : Bool) (r : Fin 4) : Shift (table i r) where
  bi := i
  bj := false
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
  cF1 := rfl
  cF0 := rfl
  cA1 := by cases i <;> rfl
  cA0 := by cases i <;> rfl
  cK1 := rfl
  cY1 := rfl
  cY0 := rfl
  cK0 := rfl
  cN1 := rfl
  cN0 := rfl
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

theorem route (i : Bool) (r : Fin 4) : (shift i r).litTurn (delay r) := by
  intro a b
  fin_cases r <;> rfl

theorem fromH (r : Fin 4) :
    run (table false r) (blank 3) (11+delay r) = some (pair 12 2 2) :=
  (shift false r).bootH rfl rfl (route false r)

theorem fromL (r : Fin 4) :
    run (table false r) (blank 5) (18+delay r) = some (pair 12 2 2) :=
  (shift false r).bootL rfl rfl (route false r)

theorem fromY (i : Bool) (r : Fin 4) :
    run (table i r) (blank 13) (16+delay r) = some (pair 12 2 2) :=
  (shift i r).bootY rfl (route i r)

theorem counter (i : Bool) (r : Fin 4) :
    ∃ s : Shift (table i r),
      act (table i r) s.qC false = none ∧ s.leftVW s.u ∧ s.leftVW s.w ∧
      13 ∈ s.qC :: s.roles18 ∧ reaches (table i r) (blank 13) (pair s.qO 2 2) := by
  refine ⟨shift i r,rfl,?_,?_,?_,16+delay r,by omega,fromY i r⟩
  · refine ⟨true,if r.val < 2 then 16 else 17,rfl,?_⟩
    change (if r.val < 2 then 16 else 17 : Fin 19) ∈ [16,17]
    split <;> simp
  · refine ⟨r.val != 0,if r.val % 2 = 0 then 16 else 17,rfl,?_⟩
    change (if r.val % 2 = 0 then 16 else 17 : Fin 19) ∈ [16,17]
    split <;> simp
  · change (13 : Fin 19) ∈ [14,0,1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18]
    decide

theorem concrete :
    run (table false 0) (blank 3) 17 = some (pair 12 2 2) ∧
    run (table false 1) (blank 3) 15 = some (pair 12 2 2) :=
  ⟨fromH 0, fromH 1⟩

end Goldbach18.Mirror41.Lit
#print axioms Goldbach18.Mirror41.Lit.only_u0
#print axioms Goldbach18.Mirror41.Lit.route
#print axioms Goldbach18.Mirror41.Lit.counter
#print axioms Goldbach18.Mirror41.Lit.fromL
#print axioms Goldbach18.Mirror41.Lit.concrete
