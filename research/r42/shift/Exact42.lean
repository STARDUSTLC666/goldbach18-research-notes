import SeedBound42
/-! The bound in the C0-halting left-return subclass is sharp.
Indices 0 and 20 perform the boot. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Goldbach18.Mirror42
open Mirror41

def witness : Machine 21 := fun q =>
  match q.val with
  | 0 => (some (true,true,20),none)
  | 1 => (some (false,false,2),some (true,true,14))
  | 2 => (some (true,false,2),some (false,false,3))
  | 3 => (some (true,false,4),some (true,false,3))
  | 4 => (some (false,true,19),some (false,true,5))
  | 5 => (some (true,true,6),some (true,true,5))
  | 6 => (some (true,false,1),some (false,true,6))
  | 7 => (some (false,false,1),some (false,true,7))
  | 8 => (some (true,true,10),some (false,false,13))
  | 9 => (some (false,true,7),some (false,true,9))
  | 10 => (some (false,true,12),some (true,false,11))
  | 11 => (some (false,false,10),some (true,false,11))
  | 12 => (some (false,true,15),some (false,true,1))
  | 13 => (some (true,true,9),some (false,true,13))
  | 14 => (none,some (false,true,7))
  | 15 => (some (false,false,16),some (false,true,16))
  | 16 => (some (true,false,17),some (true,true,16))
  | 17 => (some (true,false,17),some (false,false,18))
  | 18 => (some (true,false,10),some (true,false,18))
  | 19 => (some (true,true,8),some (true,true,19))
  | _ => (some (true,true,4),none)

def board : Shift witness where
  bi := false
  bj := false
  qA := 19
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
  cL1 := rfl
  cL0 := rfl
  cF1 := rfl
  cF0 := rfl
  cA1 := rfl
  cA0 := rfl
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

theorem boot : run witness (blank 0) 28 = some (pair 12 2 2) := by
  have f : Go witness 28 (vacant 0) (pairTape 12 2 2 [false] []) := by rfl
  have g := iterate_sound f
  rw [view_vacant,view_pairTape (allZero_cons allZero_nil) allZero_nil] at g
  exact g

theorem turns : board.turns 4 := by
  intro l r
  rfl

theorem verified : Spec witness 0 12 14 where
  sep := by decide
  boot := ⟨28,by decide,boot⟩
  rules := board.updates turns
  boundary := by
    intro q _
    exact ⟨2,by decide,two_step (m:=1) board.cO1 board.cM1 q⟩
  halt := output_halt rfl

def Subclass (k : ℕ) : Prop :=
  ∃ (M : Machine k) (s : Shift M) (a z : Fin k),
    Spec M a s.qO z ∧ act M s.qC false = none ∧ s.leftVW s.u ∧ s.leftVW s.w

theorem exact_minimum : IsLeast {k | Subclass k} 21 := by
  constructor
  · exact ⟨witness,board,0,14,verified,rfl,
      ⟨false,board.v,rfl,by simp⟩,⟨true,board.w,rfl,by simp⟩⟩
  · rintro k ⟨M,s,a,z,spec,hc,u,w⟩
    exact s.atLeast21 spec hc u w

theorem witness_no_repeat {d : Config 21} {t n : ℕ} (pos : 0 < n)
    (h : run witness (blank 0) t = some d)
    (g : run witness (blank 0) (t+n) = some d) : False :=
  blank_no_repeat verified pos h g

end Goldbach18.Mirror42
#print axioms Goldbach18.Mirror42.boot
#print axioms Goldbach18.Mirror42.verified
#print axioms Goldbach18.Mirror42.exact_minimum
#print axioms Goldbach18.Mirror42.witness_no_repeat
