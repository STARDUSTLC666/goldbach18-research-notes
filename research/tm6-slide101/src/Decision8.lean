import Sense8
/-! Precise stopping times for the two eight-state divisibility branches. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Slide6.Sense
open SixTape

def Accepts (c : Bool) (d t : ℕ) := if c then d ∣ t+1 else ¬d ∣ t+1

theorem branch (c : Bool) (d t : ℕ) (h : 0<d) :
    Accepts c d t ↔ front (sense d t).fore ≠ c := by
  unfold Accepts
  rw [← result d t h]
  cases c <;> cases front (sense d t).fore <;> decide

theorem drift (c : Bool) (n j : ℕ) (r : Bits) :
    ∃ z, iter (go8 c) (Lpos (inject H) (pad false n []) r) j = some z := by
  induction j generalizing n r with
  | zero => exact ⟨_,rfl⟩
  | succ j ih =>
    have move : iter (go8 c) (Lpos (inject H) (pad false n []) r) 1=
        some (Lpos (inject H) (pad false (n-1) []) (false::r)) := by
      cases n with
      | zero => rfl
      | succ u => rw [pad_s,Nat.add_sub_cancel];rfl
    obtain ⟨z,hz⟩ := ih (n-1) (false::r)
    rw [Nat.add_comm]
    exact ⟨z,followed move hz⟩

theorem decline (c : Bool) (d t : ℕ) (h : 0<d) (no : ¬Accepts c d t) (j : ℕ) :
    ∃ z, iter (go8 c) (start d t) (clock d t + 1 + j)=some z := by
  have e := not_not.mp (mt (branch c d t h).mpr no)
  let z := sense d t
  have move : iter (go8 c) z 1=
      some (Lpos (inject H) (pad false (t+t/d+2) []) (c::z.fore.tail)) := by
    change (table c Y (front (sense d t).fore)).map _=_
    rw [e]
    have act : table c Y c=some (c,false,inject H) := by cases c <;> rfl
    rw [act];rfl
  obtain ⟨w,f⟩ := drift c (t+t/d+2) j (c::z.fore.tail)
  exact ⟨w,followed (followed (ready c d t h) move) f⟩

theorem stopBound {α : Type} {g : α → Option α} {x y : α} {i j : ℕ}
    (a : Stops g x i) (b : iter g x j=some y) : j≤i := by
  by_contra! no
  obtain ⟨z,r,endz⟩ := a
  have bad : iter g x (i+1)=none := by
    change (iter g x i).bind g=none
    rw [r];exact endz
  rw [show j=i+1+(j-(i+1)) by omega,iter_add, bad] at b
  contradiction

theorem exactDecision (c : Bool) (d t k : ℕ) (h : 0<d) :
    Stops (go8 c) (start d t) k ↔ Accepts c d t ∧ k=clock d t := by
  have stop : Accepts c d t → Stops (go8 c) (start d t) (clock d t) := by
    intro yes
    refine ⟨_,ready c d t h,?_⟩
    change (table c Y (front (sense d t).fore)).map _=_
    have z : ∀ b : Bool, b≠c → table c Y b=none := by
      cases c <;> decide
    rw [z _ ((branch c d t h).mp yes)]
    rfl
  constructor
  · intro a
    have yes : Accepts c d t := by
      by_contra no
      obtain ⟨_,b⟩ := decline c d t h no k
      have := stopBound a b
      omega
    have low := stopBound a (ready c d t h)
    obtain ⟨_,r,_⟩ := a
    exact ⟨yes,le_antisymm (stopBound (stop yes) r) low⟩
  · rintro ⟨yes,rfl⟩
    exact stop yes
end Slide6.Sense
#print axioms Slide6.Sense.exactDecision
