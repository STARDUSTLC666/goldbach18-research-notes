import Observations
import MotionCase
/-! The four intervals are from NidoSen's Quick16 on the blank tape.
The split state of the R103b witness also permits a genuine hole. -/
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 168000
namespace Cut104
open ZeroStart

def quick : Machine 16
  | 0,false => some (true,false,5)
  | 0,true => some (true,false,6)
  | 1,false => some (false,true,10)
  | 1,true => some (true,true,1)
  | 2,false => some (false,false,0)
  | 2,true => some (true,true,2)
  | 3,false => some (false,true,2)
  | 3,true => some (true,false,14)
  | 4,false => some (false,false,9)
  | 4,true => some (false,true,14)
  | 5,false => some (true,true,5)
  | 5,true => some (true,false,12)
  | 6,false => some (false,false,7)
  | 6,true => some (false,false,6)
  | 7,false => some (true,false,8)
  | 7,true => some (true,false,7)
  | 8,false => some (false,true,1)
  | 8,true => some (false,true,11)
  | 9,false => some (false,true,9)
  | 9,true => some (false,true,14)
  | 10,false => some (false,true,13)
  | 10,true => some (false,true,3)
  | 11,false => some (false,true,5)
  | 11,true => some (true,true,11)
  | 12,false => some (false,true,2)
  | 12,true => some (true,false,6)
  | 13,false => some (true,true,13)
  | 13,true => some (true,true,2)
  | 14,false => some (true,false,15)
  | 14,true => some (true,true,14)
  | _,false => some (false,false,4)
  | _,true => some (false,false,12)

def gate : Machine 17
  | 0,false => some (true,false,5)
  | 0,true => some (true,false,6)
  | 1,false => some (false,true,10)
  | 1,true => some (true,true,1)
  | 2,false => some (false,false,0)
  | 2,true => some (true,true,2)
  | 3,false => some (false,true,2)
  | 3,true => some (true,false,14)
  | 4,false => some (false,false,9)
  | 4,true => some (false,true,14)
  | 5,false => some (true,true,5)
  | 5,true => some (true,false,12)
  | 6,false => some (false,false,7)
  | 6,true => some (false,false,6)
  | 7,false => some (true,false,8)
  | 7,true => some (true,false,7)
  | 8,false => some (false,true,1)
  | 8,true => some (false,true,11)
  | 9,false => some (false,true,9)
  | 9,true => some (false,true,14)
  | 10,false => some (false,true,13)
  | 10,true => some (false,true,3)
  | 11,false => some (false,true,5)
  | 11,true => some (true,true,11)
  | 12,false => some (false,true,2)
  | 12,true => some (true,false,6)
  | 13,false => some (true,true,13)
  | 13,true => some (true,true,2)
  | 14,false => some (true,false,15)
  | 14,true => some (true,true,14)
  | 15,false => some (false,false,4)
  | 15,true => some (false,false,16)
  | _,false => none
  | _,true => some (true,false,6)

def Both (z : Sample) (t : ℕ) : Prop :=
  (∃ x, iter (tick quick) (seed 0) t=some x ∧ Emits z quick x.state (cells x.back x.fore)) ∧
  (∃ x, iter (tick gate) (seed 0) t=some x ∧ Emits z gate x.state (cells x.back x.fore))

def tests (z w : Sample) (t j : ℕ) : Prop :=
  atTime z quick 0 t = true ∧ atTime z gate 0 t = true ∧
  sameMoves z w 16 z.size=true ∧ test z [] (pin j false) 16 z.size=true ∧
  test w [] (pin j true) 16 w.size=true

theorem package {z w : Sample} {t j : ℕ} (sz : w.size=z.size)
    (h : tests z w t j) (a : Denied z) (b : Denied w) : Both z t ∧ TotalForces z := by
  rcases h with ⟨u,v,r,p,q⟩
  exact ⟨⟨found z quick 0 t u,found z gate 0 t v⟩,byCases z w j sz r p q a b⟩

theorem ok0 : tests t00 t01 0 3 := by unfold tests;decide +kernel
theorem ok1 : tests t10 t11 320 6 := by unfold tests;decide +kernel
theorem ok2 : tests t20 t21 880 8 := by unfold tests;decide +kernel
theorem ok3 : tests t30 t31 1810 12 := by unfold tests;decide +kernel
end Cut104
#print axioms Cut104.ok3
