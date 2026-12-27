import TimeTrace
import TimeRank
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace New18.Room.Time32
open Orbit31

lemma return_zero (l r : Tape) : Path (recoil (false::l) r) (checkpoint l (false::r)) :=
  right (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (false::r)

lemma return_ones (l r : Tape) (n : ℕ) :
    Path (recoil (w (n+1) ++ false::l) r) (recoil l (w (n+1) ++ false::r)) := by
  unfold recoil
  apply seq (left (s:=.D) (a:=true) (b:=true) (t:=.Q) rfl (w n ++ false::l) (false::r))
  apply seq (west .Q rfl n (false::l) (true::false::r))
  rw [wback]
  exact left (s:=.Q) (a:=false) (b:=false) (t:=.D) rfl _ _

lemma rewind (l r : Tape) (k b : ℕ) :
    Path (finish l r k (b+1)) (L .D l (false::(w (k+b+1) ++ false::r))) := by
  apply seq (left (s:=.D) (a:=true) (b:=true) (t:=.Q) rfl
    (w k ++ false::l) (w b ++ false::r))
  apply seq (west .Q rfl k (false::l) (true::(w b ++ false::r)))
  rw [wback,Control.ones,show k+1+b=k+b+1 by omega]
  exact left (s:=.Q) (a:=false) (b:=false) (t:=.D) rfl _ _


lemma backward (l r : Tape) :
    ∃ a b : Tape, Path (recoil l r) (checkpoint a (false::b)) ∧
      marks a+marks b=marks l+marks r ∧
      frame a (false::b)=mark l false (lead r) := by
  generalize e : l.length = k
  induction k using Nat.strong_induction_on generalizing l r with
  | ind k ih =>
    obtain ⟨n,t,g,h⟩ := split_ones l
    have eq := marks_eq g
    rw [show recoil l r = recoil (w n ++ false::t) r from same_L g _ _,
      ←mark_norm l,g,mark_norm]
    cases n with
    | zero =>
      exact ⟨t,r,return_zero _ _,by simp at eq;omega,rfl⟩
    | succ n =>
      obtain ⟨a,b,u,v,j⟩ := ih t.length (by omega) t (w (n+1) ++ false::r) rfl
      rw [lead_w] at j
      rw [mark_run]
      exact ⟨a,b,seq (return_ones _ _ _) u,by simp at v eq;omega,j⟩

lemma forward (l r : Tape) (k : ℕ) :
    Rise (checkpoint l (w (k+1) ++ false::r)) (checkpoint (w (k+1) ++ false::l) r) := by
  right
  refine ⟨by simp;omega,?_⟩
  rw [here_ck,here_ck,one_frame]
  have g := size_jump l k
  unfold frame
  split
  · rw [mark_run]
    exact .inr ⟨rfl,.inr ⟨rfl,rfl,.inr g⟩⟩
  exact .inl (lt_of_le_of_lt (mark_le l false (k+1)).1 g)

lemma ordinary_growth {y : Conf} (l r : Tape) (k : ℕ) (lo : 2≤k)
    (g : Land (step (checkpoint l (w (k+1) ++ false::r))) y) :
    Rise (checkpoint l (w (k+1) ++ false::r)) y := by
  obtain ⟨d,a,_,_,_,h,u⟩ := Tick.scanned l r k 0 (k-1)
    (by omega) (by omega) (by intro b t f;omega)
  let v := (Tick.scan k 0 (k-1)).1
  change v+d=k+2 at h
  have p : Land (finish l r v (d-1)) y := g.pass ⟨_,(initTrace l r k lo).next u⟩
  by_cases one : d=1
  · rw [one,show v=k+1 by omega] at p
    have z : Path (finish l r (k+1) 0) (checkpoint (w (k+1) ++ false::l) r) :=
      right (s:=.D) (a:=false) (b:=false) (t:=.O) rfl _ _
    rw [p.eq z rfl]
    exact forward _ _ _
  obtain ⟨b,eb⟩ : ∃ b : ℕ, d-1=b+1 := ⟨d-2,by omega⟩
  rw [eb] at p
  have q := p.pass (rewind l r v b)
  rw [show v+b+1=k+1 by omega] at q
  obtain ⟨c,t,w,e,j⟩ := backward l (w (k+1) ++ false::r)
  rw [q.eq w rfl]
  right
  refine ⟨by simp at e ⊢;omega,.inr ?_⟩
  rw [lead_w] at j
  rw [here_ck,here_ck,one_frame,j]
  exact ⟨rfl,.inr ⟨rfl,rfl,.inl rfl⟩⟩

end New18.Room.Time32
#print axioms New18.Room.Time32.backward
#print axioms New18.Room.Time32.ordinary_growth
