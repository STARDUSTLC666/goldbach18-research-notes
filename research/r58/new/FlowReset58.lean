import FlowWest58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


lemma low_last {P : ℤ → ℤ → Prop} (_v : Head.Trace X Y n d P) (a : d= -(n:ℤ)) :
    ∀ c ≤ d, journal X c n=[] := by
  intro c h
  apply absent
  intro i f
  have := Contact36.bound X i
  omega

lemma to_low (v : Box X Y n d l h) (a : d= -(n:ℤ)) : Safe X Y n d (d+1) :=
  ⟨v.reach,v.net,fun i p => by have := Contact36.bound X i;omega⟩

lemma q_pass (l r : Tape) (k b : ℕ) :
    journal (finish l r k (b+1)) (-(k:ℤ)-1) (k+2) = [(.Q,false)] := by
  have a := Head.back (s:=.D) (a:=true) (b:=true) (t:=.Q) rfl
    (w k ++ false::l) (w b ++ false::r)
  have v := a.next (Head.west .Q rfl k (false::l) (true::(w b ++ false::r)))
  unfold finish
  rw [ws,List.cons_append,flipR,show k+2=1+k+1 by omega,split_run v,
    low_last v (by omega) _ (by omega),List.nil_append,
    show -(k:ℤ)-1-(-1+ -(k:ℤ))=0 by omega]
  rfl

def beginC (p q : ℕ) := R .C (z 2) (w (p+1+1) ++ false::rtape q)
def tailR (p q : ℕ) := L .R (z 2) (w (p+1) ++ false::rtape (q+1))

lemma core (p q : ℕ) : Safe (beginC p q) (tailR p q) (2*p+5) (-1) 0 := by
  rw [show 2*p+5=p+1+1+(1+(1+(p+1))) by omega]
  apply pad
  apply via (Head.east .C rfl (p+1+1) (z 2) (false::rtape q))
  apply via (Head.back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (ltape (p+1)) (rtape q))
  apply via (Head.back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl (ltape p) (true::rtape q))
  exact to_low (Head.west .R rfl (p+1) (z 2) (false::rtape (q+1))) rfl
  · omega
  omega

lemma launchC (p q : ℕ) :
    Box (Flow41.reset (p+1) q) (beginC p q) 2 2 0 2 := by
  change Box _ _ (1+1) 2 0 2
  apply Head.Trace.pad
  apply Head.Trace.next (Head.into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl []
    (false::(w (p+1+1) ++ false::rtape q)))
  exact Head.into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl [false]
    (w (p+1+1) ++ false::rtape q)
  · omega
  intros;repeat' apply And.intro;all_goals omega

lemma tailR_visits (p q : ℕ) :
    journal (tailR p q) 0 5 = [(.R,false),(.E,true),(.J,true)] ∧
    journal (tailR p q) (-1) 5 = [(.E,false)] := by
  exact ⟨rfl,rfl⟩

theorem down_visits (h : 2≤p) (q : ℕ) :
    journal (Flow41.reset p q) 1 (2*p+10) = [(.O,false),(.R,false),(.E,true),(.J,true)] ∧
    journal (Flow41.reset p q) 0 (2*p+10) = [(.D,false),(.E,false)] := by
  obtain ⟨p,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
  have y := launchC p q
  have d := core p q
  have a (c : ℤ) (u : c ≤ 1) : journal (beginC p q) (c-2) (2*p+5)=[] :=
    absent fun i v => by have := d.2.2 i v;omega
  rw [show 2*(p+1)+10=2+(2*p+5+5) by omega]
  constructor
  · rw [split_run y,Contact36.join _ _ (2*p+5) 5,a 1 (by decide),d.1,d.2.1,
      show (1:ℤ)-2-(-1)=0 by decide,(tailR_visits p q).1]
    rfl
  rw [split_run y,Contact36.join _ _ (2*p+5) 5,a 0 (by decide),d.1,d.2.1,
    show (0:ℤ)-2-(-1) = -1 by decide,(tailR_visits p q).2]
  rfl

end New18.Room.Flow58
#print axioms New18.Room.Flow58.q_pass
#print axioms New18.Room.Flow58.down_visits
