import Stop200
/-! The bound 199 for partial machines which continue past time 200
is attained. The example nevertheless halts too soon. -/
set_option autoImplicit false
set_option maxHeartbeats 29000000
set_option maxRecDepth 48000
namespace QuickCut
open ZeroStart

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

theorem ok199 : follows branch (seed 0) 16 199=true := by decide +kernel

def haltingAt (m : Machine 16) (t : ℕ) :=
  match iter (tick m) (seed 0) t with
  | some y => (tick m y).isNone
  | none => false

theorem early : Stops (tick branch) (seed 0) 427 := by
  have h : haltingAt branch 427=true := by decide +kernel
  unfold haltingAt at h
  cases e : iter (tick branch) (seed 0) 427 with
  | none => simp [e] at h
  | some y => exact ⟨y,e,by simpa [e] using h⟩

def liveBeyond (k : ℕ) := ∃ (m : Machine 16) (s : Fin 16),
  follows m (seed s) 16 k=true ∧ (∃ q b, m q b=none) ∧
    ∃ y, iter (tick m) (seed s) 201 = some y

theorem sharpLive : IsGreatest {k | liveBeyond k} 199 := by
  constructor
  · refine ⟨branch,0,ok199,⟨15,true,rfl⟩,?_⟩
    obtain ⟨y,g,_⟩ := early
    rw [show 427=201+226 from rfl,iter_add] at g
    cases e : iter (tick branch) (seed 0) 201 with
    | none => simp [e] at g
    | some z => exact ⟨z,rfl⟩
  · rintro k ⟨m,s,h,hole,_,e⟩
    by_contra! large
    have bad := forced200 m s (shorten _ _ _ _ _ (by omega) h) hole
    have := (stop_split e bad).1
    omega

end QuickCut
#print axioms QuickCut.early
#print axioms QuickCut.sharpLive
