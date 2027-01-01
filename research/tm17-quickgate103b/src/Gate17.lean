import StreamResult
/-! A one-state extension of NidoSen's table. Split M according to the cell
to its right. The simulator does not inspect that cell in a transition. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace QuickStream.Gate17
open ZeroStart

def label (q : Fin 16) (r : Bool) : Fin 17 :=
  if q=12 ∧ r=false then 16 else q.castSucc

def lift (x : X) : Whole := (label x.1 (x.2 1),x.2)

def rule : Rules (Fin 17)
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

def program : Program := fun q => (rule q false,rule q true)

theorem law : ∀ (q : Fin 16) (b r u : Bool),
    let a := table q b
    rule (label q r) b = if q=12 ∧ b=false ∧ r=false then none
      else some (a.1,a.2.1,label a.2.2 (if a.2.1 then u else a.1)) := by decide +kernel

open Classical

theorem project (x : X) :
    update program (lift x) = if alarm x then none else some (lift (go x)) := by
  let a := table x.1 (x.2 0)
  have e : (go x).2 1 = if a.2.1 then x.2 2 else a.1 := by
    change (if 1+(if a.2.1 then 1 else -1 : Int) = 0 then a.1
      else x.2 (1+(if a.2.1 then 1 else -1))) = _
    cases a.2.1 <;> rfl
  have f : (if (lift x).2 0 then (program (lift x).1).2 else (program (lift x).1).1) =
      rule (label x.1 (x.2 1)) (x.2 0) := by
    unfold lift
    cases x.2 0 <;> rfl
  unfold update
  dsimp only
  rw [f,law _ _ _ (x.2 2)]
  simp only [alarm,lift,e]
  split <;> rfl

def initial : Whole := (0,fun _ => false)
def reaches (t : Nat) := iter (update program) initial t
def quiet (t : Nat) := ∀ j, j<t → ¬ alarm (trace j)

theorem follows (t : Nat) :
    reaches t = if quiet t then some (lift (trace t)) else none := by
  classical
  induction t with
  | zero => rw [ite_eq_left (show quiet 0 from fun _ h => by omega)];rfl
  | succ t ih =>
    have e : quiet (t+1) ↔ quiet t ∧ ¬ alarm (trace t) := by
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega), h t (by omega)⟩
      · rintro ⟨h,b⟩ i hi
        rcases Nat.lt_or_eq_of_le (by omega : i≤t) with a|a
        · exact h i a
        exact a.symm ▸ b
    change (reaches t).bind _ = _
    rw [ih,show trace (t+1)=go (trace t) from runAdd start t 1]
    by_cases h : quiet t
    · rw [ite_eq_left h,Option.bind_some,project]
      by_cases b : alarm (trace t) <;> simp [e,h,b]
    · simp [e,h]

end QuickStream.Gate17
#print axioms QuickStream.Gate17.project
#print axioms QuickStream.Gate17.follows
