import RoomOrbit
/-! A zipper specifies a finite restriction of the full tape;
the cells outside this restriction remain completely arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Room
open Motion

def View (x : FullConf) (l r : Tape) :=
  (∀ (i : ℕ) b, l[i]?=some b → x.2 (-↑i-1)=b) ∧
  (∀ (i : ℕ) b, r[i]?=some b → x.2 (↑i+1)=b)

variable {x : FullConf} {l r : Tape} {b : Bool}

lemma read (x : FullConf) (z : ℤ) :
    (fullStep x).2 z = if z+delta x=0 then (Motion.code x).1 else x.2 (z+delta x) := by
  rfl

lemma right_head (h : View x l (b::r)) (d : dir x=true) :
    (fullStep x).2 0=b := by
  have v := h.2 0 b rfl
  rw [read,delta,d]
  exact v

lemma left_head (h : View x (b::l) r) (d : dir x=false) :
    (fullStep x).2 0=b := by
  have v := h.1 0 b rfl
  rw [read,delta,d]
  exact v

theorem View.right (h : View x l r) (d : dir x=true) :
    View (fullStep x) ((Motion.code x).1::l) r.tail := by
  have e : delta x=1 := by rw [delta,d];rfl
  constructor
  · intro i b v
    rw [read,e]
    cases i with
    | zero => exact Option.some.inj v
    | succ i =>
      rw [ite_eq_right (by omega),show -(↑(i+1:ℕ):ℤ)-1+1= -↑i-1 by omega]
      exact h.1 i b v
  intro i b v
  rw [read,e,ite_eq_right (by omega),
    show (i:ℤ)+1+1=↑(i+1:ℕ)+1 by omega]
  apply h.2 _ _ 
  cases r with
  | nil => simp at v
  | cons _ _ => exact v

theorem View.left (h : View x l r) (d : dir x=false) :
    View (fullStep x) l.tail ((Motion.code x).1::r) := by
  have e : delta x= -1 := by rw [delta,d];rfl
  constructor
  · intro i b v
    rw [read,e,ite_eq_right (by omega),
      show -(i:ℤ)-1+ -1= -↑(i+1:ℕ)-1 by omega]
    apply h.1 _ _
    cases l with
    | nil => simp at v
    | cons _ _ => exact v
  intro i b v
  rw [read,e]
  cases i with
  | zero => exact Option.some.inj v
  | succ i =>
    rw [ite_eq_right (by omega),show (↑(i+1:ℕ):ℤ)+1+ -1=↑i+1 by omega]
    exact h.2 i b v

def fill (s : State) (l : Tape) (h : Bool) (r : Tape) : FullConf :=
  (s,fun z => if z=0 then h else if z<0 then l[(-z-1).toNat]?.getD false
    else r[(z-1).toNat]?.getD false)

theorem fill_ok (s : State) (l : Tape) (h : Bool) (r : Tape) :
    View (fill s l h r) l r := by
  constructor
  · intro i b v
    simp only [fill,ite_eq_right (show -(i:ℤ)-1≠0 by omega),
      ite_eq_left (show -(i:ℤ)-1<0 by omega),
      show (-(-(i:ℤ)-1)-1).toNat=i by omega,v]
    rfl
  intro i b v
  simp only [fill,ite_eq_right (show (i:ℤ)+1≠0 by omega),
    ite_eq_right (show ¬(i:ℤ)+1<0 by omega),
    show ((i:ℤ)+1-1).toNat=i by omega,v]
  rfl

end New18.Room
#print axioms New18.Room.View.left
#print axioms New18.Room.View.right
#print axioms New18.Room.fill_ok
