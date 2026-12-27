import Control
import Trial
import Modulo
/-! A finite list tape, with no restriction on either side.
The number of marked cells is independent of the trailing zero padding. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Orbit31
open Control

def checkpoint (l r : Tape) := R .O (false::l) r
def recoil (l r : Tape) := L .D l (false::r)
def size (l : Tape) := (norm (false::l)).length
def marks : Tape → ℕ
  | [] => 0
  | false::t => marks t
  | true::t => marks t + 1

def mass (x : Conf) := marks x.l + (if x.h then 1 else 0) + marks x.r

@[simp] lemma marks_nil : marks [] = 0 := rfl
@[simp] lemma marks_zero (l : Tape) : marks (false::l)=marks l := rfl
@[simp] lemma marks_one (l : Tape) : marks (true::l)=marks l+1 := rfl
@[simp] lemma marks_push (l : Tape) (b : Bool) : marks (push b l) = marks (b::l) := by
  cases b <;> cases l <;> rfl
@[simp] lemma marks_norm (l : Tape) : marks (norm l) = marks l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change marks (push b (norm l)) = _
    rw [marks_push]
    cases b <;> simp [ih]
@[simp] lemma marks_w (k : ℕ) (l : Tape) : marks (w k ++ l)=marks l+k := by
  induction k with
  | zero => simp [w0]
  | succ k ih => rw [ws,List.cons_append,marks_one,ih,Nat.add_assoc]
@[simp] lemma marks_z (k : ℕ) (l : Tape) : marks (z k ++ l)=marks l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zs,List.cons_append,marks_zero,ih]

@[simp] lemma mass_R (s : State) (l r : Tape) : mass (R s l r) = marks l+marks r := by
  cases r with
  | nil => simp [R,mass]
  | cons b r => cases b <;> simp [R,mass];omega

@[simp] lemma mass_L (s : State) (l r : Tape) : mass (L s l r) = marks l+marks r := by
  cases l with
  | nil => simp [L,mass]
  | cons b l => cases b <;> simp [L,mass]

@[simp] lemma mass_checkpoint (l r : Tape) :
    mass (checkpoint l r) = marks l+marks r := by simp [checkpoint]
@[simp] lemma mass_recoil (l r : Tape) :
    mass (recoil l r) = marks l+marks r := by simp [recoil]

lemma size_jump (l : Tape) (n : ℕ) :
    size l < size (w (n+1) ++ false::l) := by
  change _ < (push false (norm (w (n+1) ++ false::l))).length
  rw [norm_ones,ws,List.cons_append]
  simp [size,push];omega

lemma size_push (l : Tape) : size l ≤ size (false::l) := by
  change (norm (false::l)).length ≤ (push false (norm (false::l))).length
  cases norm (false::l) <;> simp [push]

lemma split_ones (l : Tape) : ∃ n t, norm l = norm (w n ++ false::t) ∧
    (t : Tape).length+n≤l.length := by
  induction l with
  | nil => exact ⟨0,[],rfl,le_rfl⟩
  | cons b l ih =>
    cases b with
    | false => exact ⟨0,l,rfl,by simp⟩
    | true =>
      obtain ⟨n,t,g,h⟩ := ih
      exact ⟨n+1,t,congrArg (List.cons true) g,by simp;omega⟩

lemma split_zeros (l : Tape) :
    norm l=[] ∨ ∃ n t, l=z n ++ true::t := by
  induction l with
  | nil => exact .inl rfl
  | cons b l ih =>
    cases b with
    | true => exact .inr ⟨0,l,rfl⟩
    | false =>
      rcases ih with h|⟨n,t,g⟩
      · left;change push false (norm l)=[];rw [h];rfl
      · right;exact ⟨n+1,t,congrArg (List.cons false) g⟩

lemma norm_cons {l t : Tape} (h : norm l=norm t) (b : Bool) :
    norm (b::l)=norm (b::t) := congrArg (push b) h

lemma norm_append {l t : Tape} (h : norm l=norm t) (a : Tape) :
    norm (a++l)=norm (a++t) := by
  induction a with
  | nil => exact h
  | cons b a ih => exact norm_cons ih b

lemma same_R {r t : Tape} (h : norm r=norm t) (s : State) (l : Tape) :
    R s l r = R s l t := by
  unfold R
  rw [←nh r,←nh t,←nt r,←nt t,h]

lemma same_L {l t : Tape} (h : norm l=norm t) (s : State) (r : Tape) :
    L s l r = L s t r := by
  unfold L
  rw [←nh l,←nh t,←nt l,←nt t,h]

lemma marks_eq {l t : Tape} (h : norm l=norm t) : marks l=marks t := by
  rw [←marks_norm l,h,marks_norm]

lemma same_right {r t : Tape} (h : norm r=norm t) (l : Tape) :
    checkpoint l r=checkpoint l t := same_R h _ _

lemma same_left {l t : Tape} (h : norm l=norm t) (r : Tape) :
    checkpoint l r=checkpoint t r := by simp [checkpoint,R,norm_cons h false]

lemma recoil_zero (l r : Tape) : Go (recoil (false::l) r) (checkpoint l (false::r)) :=
  into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (false::r)

lemma recoil_ones (l r : Tape) (n : ℕ) :
    Go (recoil (w (n+1) ++ false::l) r) (recoil l (w (n+1) ++ false::r)) := by
  unfold recoil
  apply chain (back (s:=.D) (a:=true) (b:=true) (t:=.Q) rfl (w n ++ false::l) (false::r))
  apply chain (west .Q rfl n (false::l) (true::false::r))
  rw [wback]
  exact back (s:=.Q) (a:=false) (b:=false) (t:=.D) rfl _ _

lemma recoil_done (l r : Tape) :
    ∃ a b : Tape, Go (recoil l r) (checkpoint a (false::b)) ∧
      marks a+marks b=marks l+marks r := by
  generalize e : l.length = k
  induction k using Nat.strong_induction_on generalizing l r with
  | ind k ih =>
    obtain ⟨n,t,g,h⟩ := split_ones l
    have eq := marks_eq g
    rw [show recoil l r = recoil (w n ++ false::t) r from same_L g _ _]
    cases n with
    | zero =>
      exact ⟨t,r,recoil_zero _ _,by simp at eq;omega⟩
    | succ n =>
      obtain ⟨a,b,u,v⟩ := ih t.length (by omega) t (w (n+1) ++ false::r) rfl
      exact ⟨a,b,chain (recoil_ones _ _ _) u,by simp at v eq;omega⟩

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.recoil_done
