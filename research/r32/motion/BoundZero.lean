import BoundLoop
/-! Dynamics at a zero checkpoint. If the next cell is also zero,
the P sweep creates new marks. Otherwise C moves one mark and E/J
either shortens a block or moves to the next adjacent zero pair. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Orbit31
open Control

lemma EJ (l r : Tape) :
    Go (L .E (false::l) (true::r)) (checkpoint (false::l) r) := by
  apply chain (into (s:=.E) (a:=false) (b:=false) (t:=.J) rfl l (true::r))
  exact into (s:=.J) (a:=true) (b:=false) (t:=.O) rfl _ _

lemma skip_one (l r : Tape) :
    Go (L .R (false::l) (false::true::r)) (checkpoint (false::true::l) r) := by
  apply chain (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl l (false::true::r))
  exact EJ _ _

lemma skip_many (l r : Tape) (a n : ℕ) :
    Go (L .R (w (n+1) ++ false::(w a ++ false::l)) (false::true::r))
      (checkpoint (false::l) (w a ++ (w (n+1) ++ false::true::r))) := by
  let t := w a ++ false::l
  apply chain (west .R rfl (n+1) (false::t) (false::true::r))
  apply chain (into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl t
    (w (n+1) ++ false::true::r))
  apply chain (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl (true::t)
    (w n ++ false::true::r))
  apply chain (back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl t
    (w (n+1) ++ false::true::r))
  apply chain (west .E rfl a (false::l) (true::(w (n+1) ++ false::true::r)))
  rw [wback]
  exact EJ _ _

lemma strip (l r : Tape) (n : ℕ) :
    Go (checkpoint l (false::(w (n+1) ++ false::r)))
      (L .R (w n ++ false::false::l) (false::true::r)) := by
  apply chain (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl (false::l)
    (w (n+1) ++ false::r))
  apply chain (east .C rfl (n+1) (false::false::l) (false::r))
  apply chain (back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl
    (w (n+1) ++ false::false::l) r)
  exact back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl _ _

lemma shift_pair (l r : Tape) :
    Go (checkpoint l (false::true::false::r)) (checkpoint (false::true::false::l) r) :=
  chain (strip l r 0) (skip_one (false::l) r)

lemma shorten (l r : Tape) (n : ℕ) :
    Go (checkpoint l (false::(w (n+2) ++ false::r)))
      (checkpoint (false::l) (w (n+1) ++ false::true::r)) :=
  chain (strip l r (n+1)) (skip_many l r 0 n)

lemma restore (l r : Tape) :
    ∃ u v, Go (L .R l (false::true::r)) (checkpoint u v) ∧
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
    Go (checkpoint l (false::false::r)) (L .P (false::false::l) (true::r)) := by
  apply chain (into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl (false::l) (false::r))
  exact back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl _ _

lemma fill_gap (l r : Tape) (n : ℕ) :
    Go (L .P (z (n+2) ++ true::l) (true::r))
      (L .R l (false::true::(w (n+2) ++ r))) := by
  apply chain ((ls (by decide : State.P≠.O)
    (show action .P false=(true,false,.P) from rfl) (n+2) (true::l) (true::r)).go
      (by intro e;cases e))
  rw [show List.replicate (n+2) true=w (n+2) from rfl,wback]
  exact back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl _ _

lemma Top.no_empty {x : Conf} {M : ℕ} (p : Top x M) (l r : Tape)
    (e : High x M l (false::false::r)) : False := by
  have f := chain e.1 (open_gap l r)
  rcases split_zeros l with h | ⟨n,t,rfl⟩
  · have z : norm (false::false::l)=norm [] := by
      change push false (push false (norm l))=[]
      rw [h];rfl
    rw [same_L z] at f
    exact p.no_P _ f
  obtain ⟨u,v,g,j⟩ := restore t (w (n+2) ++ r)
  have hm := p.cap _ _ (chain (chain f (fill_gap t r n)) g)
  have y := e.2
  simp at y j
  omega

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.shift_pair
#print axioms New18.Room.Orbit31.shorten
#print axioms New18.Room.Orbit31.Top.no_empty
