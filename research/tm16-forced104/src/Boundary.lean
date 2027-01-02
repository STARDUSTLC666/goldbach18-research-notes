import Forced
/-! Sharp examples. The two partial tables come from R103b. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace Cut104
open ZeroStart

def near : Machine 16
  | 0,false => some (true,false,12)
  | 0,true => some (true,false,1)
  | 1,false => some (false,false,5)
  | 1,true => some (false,false,1)
  | 2,false => some (false,false,0)
  | 2,true => some (true,true,2)
  | 3,false => some (false,false,9)
  | 3,true => some (false,true,4)
  | 4,false => some (true,false,6)
  | 4,true => some (true,true,4)
  | 5,false => some (true,false,11)
  | 5,true => some (true,false,5)
  | 6,false => some (false,false,3)
  | 6,true => some (false,false,0)
  | 7,false => some (false,true,12)
  | 7,true => some (true,true,7)
  | 8,false => some (false,true,14)
  | 8,true => some (true,true,8)
  | 9,false => some (false,true,9)
  | 9,true => some (false,true,4)
  | 10,false => some (false,true,2)
  | 10,true => some (true,false,4)
  | 11,false => some (false,true,8)
  | 11,true => some (false,true,7)
  | 12,false => some (true,true,15)
  | 12,true => some (true,false,10)
  | 13,false => some (true,true,13)
  | 13,true => some (true,true,2)
  | 14,false => some (false,true,13)
  | 14,true => some (false,true,10)
  | _,false => none
  | _,true => some (true,false,0)

def branch : Machine 16
  | 0,false => some (true,false,12)
  | 0,true => some (true,false,1)
  | 1,false => some (false,false,5)
  | 1,true => some (false,false,1)
  | 2,false => some (false,false,0)
  | 2,true => some (true,true,2)
  | 3,false => some (false,false,15)
  | 3,true => some (false,true,4)
  | 4,false => some (true,false,6)
  | 4,true => some (true,true,4)
  | 5,false => some (true,false,11)
  | 5,true => some (true,false,5)
  | 6,false => some (false,false,3)
  | 6,true => some (false,false,0)
  | 7,false => some (false,true,9)
  | 7,true => some (true,true,7)
  | 8,false => some (false,true,14)
  | 8,true => some (true,true,8)
  | 9,false => some (false,true,3)
  | 9,true => some (true,false,10)
  | 10,false => some (false,true,2)
  | 10,true => some (true,false,4)
  | 11,false => some (false,true,8)
  | 11,true => some (false,true,7)
  | 12,false => some (true,true,12)
  | 12,true => some (true,false,0)
  | 13,false => some (true,true,13)
  | 13,true => some (true,true,2)
  | 14,false => some (false,true,13)
  | 14,true => some (false,true,10)
  | _,false => some (false,true,7)
  | _,true => none

theorem fromSeed {m : Machine 16} {w : Word} (h : followsList m (seed 0) w=true) :
    plays m 0 (fun _ => false) w := by
  have t : cells [] [] = fun _ => false := by
    funext i
    cases i <;> simp [cells]
  simpa only [seed,t] using sound _ _ h

theorem boundary :
    prefix200.length=200 ∧ plays quick 0 (fun _ => false) prefix200 ∧
    hole near ∧ plays near 0 (fun _ => false) prefix200 ∧
    hole branch ∧ plays branch 0 (fun _ => false)
      (word firstB 16 199 ++ [(false,true),(false,false)]) ∧
    prefix200=word firstB 16 199 ++ [(true,true)] := by
  refine ⟨?_,fromSeed ?_,⟨15,false,rfl⟩,fromSeed ?_,⟨15,true,rfl⟩,fromSeed ?_,?_⟩
  all_goals decide +kernel

end Cut104
#print axioms Cut104.boundary
