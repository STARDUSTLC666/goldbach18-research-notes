import TimeTotal
/-! Twice the first moment of the marks. The offset correction handles
the head on the leftmost pair of zeroes, where normalization has cut
off the whole left suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace New18.Room.Time32.Short
open Orbit31

def wt : Tape → ℤ
  | [] => 0
  | b::l => wt l + 2*(marks (b::l) : ℤ)

def height (l : Tape) (b : Bool) : ℤ :=
  if b then size l else (size (false::l) : ℤ) - 1

def H (x : Conf) : ℤ := height x.l.tail x.h
def P (x : Conf) : ℤ := wt (x.h::x.r) - wt x.l.tail + 2 * H x * (mass x:ℤ)

@[simp] lemma wt0 (l : Tape) : wt (false::l)=wt l+2*(marks l:ℤ) := rfl
@[simp] lemma wt1 (l : Tape) :
    wt (true::l)=wt l+2*((marks l:ℤ)+1) := by rw [wt,marks_one];push_cast;rfl

@[simp] lemma wtW (k : ℕ) (l : Tape) :
    wt (w k ++ l) = wt l+2*k*(marks l:ℤ)+(k:ℤ)*(k+1) := by
  induction k with
  | zero => simp [w0]
  | succ k ih =>
    rw [ws,List.cons_append,wt1,ih,marks_w]
    push_cast
    ring

@[simp] lemma wtZ (k : ℕ) (l : Tape) :
    wt (z k ++ l) = wt l+2*k*(marks l:ℤ) := by
  induction k with
  | zero => simp [z0]
  | succ k ih =>
    rw [zs,List.cons_append,wt0,ih,marks_z]
    push_cast
    ring

lemma wt_norm (l : Tape) : wt (norm l)=wt l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e : wt (push b (norm l)) = wt (b::norm l) := by
      cases b <;> cases norm l <;> rfl
    change wt (push b (norm l))=_
    rw [e,wt,wt,ih]
    cases b <;> simp

lemma P_ck (l r : Tape) :
    P (checkpoint l r)=wt r - wt l + 2 * height l (r.headD false) * ((marks l:ℤ)+marks r) := by
  unfold P H
  rw [mass_checkpoint]
  have left : (checkpoint l r).l.tail=norm l := nt (false::l)
  have hh : (checkpoint l r).h=r.headD false := rfl
  have e : wt ((checkpoint l r).h::(checkpoint l r).r)=wt r := by
    change wt (r.headD false::norm r.tail)=_
    cases r with
    | nil => rfl
    | cons b r => cases b <;> simp [wt_norm]
  have z : size (false::norm l)=size (false::l) :=
    congrArg List.length (norm_cons (norm_cons (norm_twice l) false) false)
  rw [e,left,wt_norm,hh]
  simp [height,size_norm,z]

lemma size_pre_zero (n : ℕ) (l : Tape) :
    size (z n ++ true::l)=(norm l).length+n+2 := by
  have a (k : ℕ) : norm (z k ++ true::l) = z k ++ true::norm l := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change push false (norm (z k ++ true::l))=_
      rw [ih]
      cases k <;> rfl
  change (norm (z (n+1) ++ true::l)).length=_
  rw [a]
  simp [z]
  omega

lemma size_pre_one (n : ℕ) (l : Tape) :
    size (w (n+1) ++ l)=(norm l).length+n+2 := by
  change size (z 0 ++ true::(w n ++ l))=_
  rw [size_pre_zero,Control.norm_ones]
  simp [w];omega

lemma size_append (n : ℕ) (l : Tape) :
    size (w (n+1) ++ false::l)=size l+n+2 := size_pre_one _ _

lemma size_twice (l : Tape) : size (false::l)≤size l+1 := by
  change (push false (norm (false::l))).length ≤ (norm (false::l)).length+1
  cases norm (false::l) <;> simp [push]

lemma height_hi (l : Tape) (b : Bool) : height l b ≤ size l := by
  cases b <;> simp [height]
  have := size_twice l
  omega

lemma height_lo (l : Tape) (b : Bool) : (size l:ℤ)-1 ≤ height l b := by
  have := size_push l
  cases b <;> simp [height];omega

lemma height_z (n : ℕ) (l : Tape) (b : Bool) :
    height (z n ++ true::l) b = (norm l).length+(n:ℤ)+2 := by
  have g : size (false::(z n ++ true::l))=(norm l).length+(n+1)+2 :=
    size_pre_zero (n+1) l
  cases b <;> simp [height,g,size_pre_zero];omega

lemma height_w (n : ℕ) (l : Tape) (b : Bool) :
    height (w (n+1) ++ false::l) b = (size l:ℤ)+n+2 := by
  change height (z 0 ++ true::(w n ++ false::l)) b=_
  rw [height_z,Control.norm_ones]
  simp [w,size];omega

end New18.Room.Time32.Short
#print axioms New18.Room.Time32.Short.P_ck
