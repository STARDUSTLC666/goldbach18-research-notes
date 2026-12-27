import BoundFinal
import OrbitClip
/-! Leftmost marker of the current segment of nonempty runs. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Time32
open Orbit31 Control

def count (x : Conf) : ℕ → ℕ
  | 0 => 0
  | t+1 => count x t + if (run step x t).s=.O then 1 else 0

def lead : Tape → ℕ
  | [] => 0
  | false::_ => 0
  | true::t => lead t + 1

def mark : Tape → Bool → ℕ → ℕ × ℕ
  | [],_,k => (0,k)
  | false::l,false,k => (size l,k)
  | false::l,true,k => mark l false k
  | true::l,false,_ => mark l true 1
  | true::l,true,k => mark l true (k+1)

def frame (l r : Tape) : ℕ × ℕ :=
  if r.headD false then mark l false (lead r) else (size l,lead r.tail)

@[simp] lemma lead_w (n : ℕ) (r : Tape) : lead (w n ++ false::r) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ws,List.cons_append,lead,ih]

lemma mark_w (u n : ℕ) (l : Tape) :
    mark (w n ++ false::l) true u = mark l false (n+u) := by
  induction n generalizing u with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [ws,List.cons_append,mark,ih,show n+(u+1)=n+1+u by omega]

lemma mark_run (n : ℕ) (l : Tape) (u : ℕ) :
    mark (w (n+1) ++ false::l) false u=mark l false (n+1) := by
  rw [ws,List.cons_append,mark,mark_w]

lemma size_norm (l : Tape) : size (norm l) = size l :=
  congrArg List.length (norm_cons (norm_twice l) false)

lemma mark_norm (l : Tape) (d : Bool) (u : ℕ) :
    mark (norm l) d u=mark l d u := by
  induction l generalizing d u with
  | nil => rfl
  | cons b l ih =>
    change mark (push b (norm l)) d u=_
    cases b with
    | true => cases d <;> simp [mark,push,ih]
    | false =>
      cases d with
      | false =>
        rw [mark,←size_norm]
        cases norm l <;> rfl
      | true =>
        rw [mark,←ih false u]
        cases norm l <;> rfl

lemma lead_norm (l : Tape) : lead (norm l) = lead l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change lead (push b (norm l)) = _
    cases b with
    | false => cases norm l <;> rfl
    | true => exact congrArg Nat.succ ih

lemma size_true (l : Tape) : size l ≤ size (true::l) := by
  change (push false (norm l)).length ≤ (false::true::norm l).length
  cases norm l <;> simp [push]

lemma lead_le (l : Tape) : lead l≤marks l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    cases b <;> simp [lead,ih]

lemma mark_le (l : Tape) (d : Bool) (k : ℕ) :
    (mark l d k).1 ≤ size l ∧ (mark l d k).2 ≤ marks l+k := by
  induction l generalizing d k with
  | nil => exact ⟨le_rfl,by simp [mark]⟩
  | cons b l ih =>
    have t := size_true l
    have f := size_push l
    have a := ih true 1
    have c := ih true (k+1)
    have e := ih false k
    cases b <;> cases d <;> simp only [mark,marks_one,marks_zero] <;> omega

lemma frame_le (l r : Tape) :
    (frame l r).1 ≤ size l ∧ (frame l r).2 ≤ marks l+marks r := by
  unfold frame
  split
  · have a := mark_le l false (lead r)
    have b := lead_le r
    omega
  have u := lead_le r.tail
  cases r with
  | nil => exact ⟨le_rfl,by simp [lead]⟩
  | cons b r => cases b <;> simp at u ⊢ <;> omega

def here (x : Conf) := frame x.l.tail (x.h::x.r)

lemma here_ck (l r : Tape) : here (checkpoint l r)=frame l r := by
  change frame (norm (false::l)).tail (r.headD false::norm r.tail) = _
  rw [nt]
  cases r with
  | nil => simp [frame,size_norm,lead_norm]
  | cons b r =>
    cases b <;> simp [frame,lead,lead_norm,mark_norm,size_norm]

lemma zero_frame (l r : Tape) :
    frame l (false::r)=(size l,lead r) := rfl

lemma one_frame (l r : Tape) (k : ℕ) :
    frame l (w (k+1) ++ false::r) = mark l false (k+1) := by
  unfold frame
  rw [ite_eq_left (by rfl),lead_w]

end New18.Room.Time32
#print axioms New18.Room.Time32.frame_le
#print axioms New18.Room.Time32.here_ck
