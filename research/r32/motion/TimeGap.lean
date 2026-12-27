import TimeTrace
import TimeRank
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace New18.Room.Time32
open Orbit31


lemma EJ (l r : Tape) :
    Path (L .E (false::l) (true::r)) (checkpoint (false::l) r) := by
  apply seq (right (s:=.E) (a:=false) (b:=false) (t:=.J) rfl l (true::r))
  exact right (s:=.J) (a:=true) (b:=false) (t:=.O) rfl _ _

lemma skip_one (l r : Tape) :
    Path (L .R (false::l) (false::true::r)) (checkpoint (false::true::l) r) := by
  apply seq (right (s:=.R) (a:=false) (b:=true) (t:=.E) rfl l (false::true::r))
  exact EJ _ _

lemma skip_many (l r : Tape) (a n : ℕ) :
    Path (L .R (w (n+1) ++ false::(w a ++ false::l)) (false::true::r))
      (checkpoint (false::l) (w a ++ (w (n+1) ++ false::true::r))) := by
  let t := w a ++ false::l
  apply seq (west .R rfl (n+1) (false::t) (false::true::r))
  apply seq (right (s:=.R) (a:=false) (b:=true) (t:=.E) rfl t
    (w (n+1) ++ false::true::r))
  apply seq (left (s:=.E) (a:=true) (b:=true) (t:=.E) rfl (true::t)
    (w n ++ false::true::r))
  apply seq (left (s:=.E) (a:=true) (b:=true) (t:=.E) rfl t
    (w (n+1) ++ false::true::r))
  apply seq (west .E rfl a (false::l) (true::(w (n+1) ++ false::true::r)))
  rw [wback]
  exact EJ _ _

lemma strip (l r : Tape) (n : ℕ) :
    Path (step (checkpoint l (false::(w (n+1) ++ false::r))))
      (L .R (w n ++ false::false::l) (false::true::r)) := by
  rw [checkpoint,rstep (show action .O false=(false,true,.C) from rfl)]
  apply seq (east .C rfl (n+1) (false::false::l) (false::r))
  apply seq (left (s:=.C) (a:=false) (b:=true) (t:=.P) rfl
    (w (n+1) ++ false::false::l) r)
  exact left (s:=.P) (a:=true) (b:=false) (t:=.R) rfl _ _

lemma shift_pair (l r : Tape) :
    Path (step (checkpoint l (false::true::false::r))) (checkpoint (false::true::false::l) r) :=
  seq (strip l r 0) (skip_one (false::l) r)

lemma shorten (l r : Tape) (n : ℕ) :
    Path (step (checkpoint l (false::(w (n+2) ++ false::r))))
      (checkpoint (false::l) (w (n+1) ++ false::true::r)) :=
  seq (strip l r (n+1)) (skip_many l r 0 n)

lemma restore (l r : Tape) :
    ∃ u v, Path (L .R l (false::true::r)) (checkpoint u v) ∧
      marks u+marks v=marks l+marks r+1 := by
  obtain ⟨n,t,h,_⟩ := split_ones l
  rw [same_L h]
  have w₁ := marks_eq h
  cases n with
  | zero =>
    exact ⟨_,_,skip_one t r,by simp at w₁ ⊢;omega⟩
  | succ n =>
    obtain ⟨a,y,g,_⟩ := split_ones t
    have w₂ := marks_eq g
    rw [same_L (norm_append (norm_cons g false) (w (n+1)))]
    exact ⟨_,_,skip_many y r a n,by simp at w₁ w₂ ⊢;omega⟩

lemma open_gap (l r : Tape) :
    Path (step (checkpoint l (false::false::r))) (L .P (false::false::l) (true::r)) := by
  rw [checkpoint,rstep (show action .O false=(false,true,.C) from rfl)]
  exact left (s:=.C) (a:=false) (b:=true) (t:=.P) rfl _ _

lemma fill_gap (l r : Tape) (n : ℕ) :
    Path (L .P (z (n+2) ++ true::l) (true::r))
      (L .R l (false::true::(w (n+2) ++ r))) := by
  apply seq ⟨_,ls (by decide : State.P≠.O)
    (show action .P false=(true,false,.P) from rfl) (n+2) (true::l) (true::r)⟩
  rw [show List.replicate (n+2) true=w (n+2) from rfl,wback]
  exact left (s:=.P) (a:=true) (b:=false) (t:=.R) rfl _ _


lemma empty_growth {y : Conf} (l r : Tape)
    (e : Land (step (checkpoint l (false::false::r))) y) :
    Rise (checkpoint l (false::false::r)) y := by
  have f := e.pass (open_gap l r)
  rcases split_zeros l with h | ⟨n,t,rfl⟩
  · have z : norm (false::false::l)=norm [] := by
      change push false (push false (norm l))=[]
      rw [h];rfl
    rw [same_L z] at f
    exfalso
    apply f.exclude (fun b => ∃ u,b=L .P [] u) ⟨_,rfl⟩
    · rintro _ ⟨u,rfl⟩
      exact ⟨true::u,rfl⟩
    rintro _ ⟨u,rfl⟩
    intro a;cases a
  obtain ⟨u,v,g,j⟩ := restore t (w (n+2) ++ r)
  have eq := f.eq (seq (fill_gap t r n) g) rfl
  left
  rw [eq]
  simp at j ⊢
  omega

lemma one_growth {y : Conf} (l r : Tape)
    (e : Land (step (checkpoint l (false::true::false::r))) y) :
    Rise (checkpoint l (false::true::false::r)) y := by
  rw [e.eq (shift_pair l r) rfl]
  right
  refine ⟨by simp;omega,.inl ?_⟩
  rw [here_ck,here_ck,zero_frame]
  have gt : size l < size (true::false::l) := size_jump l 0
  unfold frame
  split
  · rw [mark];exact gt
  exact gt.trans_le (size_push _)

lemma many_growth {y : Conf} (l r : Tape) (n : ℕ)
    (e : Land (step (checkpoint l (false::(w (n+2) ++ false::r)))) y) :
    Rise (checkpoint l (false::(w (n+2) ++ false::r))) y := by
  rw [e.eq (shorten l r n) rfl]
  right
  refine ⟨by simp;omega,.inr ?_⟩
  rw [here_ck,here_ck,zero_frame,one_frame,mark,lead_w]
  exact ⟨rfl,.inl (Nat.lt_succ_self _)⟩

end New18.Room.Time32
#print axioms New18.Room.Time32.empty_growth
#print axioms New18.Room.Time32.one_growth
#print axioms New18.Room.Time32.many_growth
