import FlowShort59
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow59
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


def fiveStart (p q : ℕ) :=
  L .E (w 3 ++ z 2) (w p ++ (w (q+1) ++ false::rtape 2))

lemma entering (a q : ℕ) :
    Box (rightEnd (a+1) (q+1)) (fiveStart a q) (a+q+9) (-↑a-↑q-3) (-↑a-↑q-3) 2 := by
  rw [show a+q+9=1+(1+(1+(1+(1+(1+(q+1+(1+(1+a)))))))) by omega]
  let p := a+1
  let l := w (q+1+1) ++ false::ltape p
  apply Head.Trace.pad
  apply Head.Trace.next (Head.into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (z 2))
  apply Head.Trace.next (Head.into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl (false::l) (z 1))
  apply Head.Trace.next (Head.back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (false::false::l) [])
  apply Head.Trace.next (Head.back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl (false::l) [true])
  apply Head.Trace.next (Head.back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl l [true,true])
  apply Head.Trace.next (Head.back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl
    (w (q+1) ++ false::ltape p) (rtape 2))
  apply Head.Trace.next (Head.west .R rfl (q+1) (false::ltape p) (false::rtape 2))
  apply Head.Trace.next (Head.into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl (ltape p)
    (w (q+1) ++ false::rtape 2))
  apply Head.Trace.next (Head.back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl (true::ltape p)
    (w q ++ false::rtape 2))
  have y := Head.west .E rfl a (w 3 ++ z 2) (w (q+1) ++ false::rtape 2)
  rw [ones] at y
  exact y
  · omega
  intros;repeat' apply And.intro;all_goals omega

lemma at_time (v : Reached t X (c+2)) (n : ℕ) :
    Flow41.square (t+n) c=cell (run step X n) (-2-shift X n) := by
  have w : Reached (t+n) (run step X n) (c+2+shift X n) :=
    ⟨by rw [run_add,v.config],Span47.follow v _⟩
  rw [Flow41.square,w.bit,show c-(c+2+shift X n)= -2-shift X n by omega]

lemma five (v : Reached t (fiveStart p q) (c+2)) : Signal c (t+5) := by
  refine ⟨by omega,?_,?_⟩
  · rw [at_time v];rfl
  intro i l h
  obtain ⟨n,e,b⟩ : ∃ n, i=t+n ∧ n≤4 := ⟨i-t,by omega,by omega⟩
  rw [e,at_time v]
  interval_cases n <;> rfl

theorem winning (v : Reached t (pair p q) c) (hp : 2≤p) (hq : 2≤q)
    (h : Flow40.tests p q) : Signal c (t+Flow40.ticks p q) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+1 := ⟨p-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+1 := ⟨q-1,by omega⟩
  have y := Flow36.cost_spec hp h.1 [false] (rtape (b+1))
  rw [at_pair] at y
  have m := Flow36.cost_spec hq h.2 (ltape (a+1)) (z 2)
  have e := (((v.follow y).follow (Head.second (a+1) (b+1))).follow m).follow (entering a b)
  rw [show c+(↑(a+1:ℕ)+1)+1+(↑(b+1:ℕ)+1)+(-↑a-↑b-3)=c+2 by omega] at e
  rw [Flow40.ticks,ite_eq_left h.1,ite_eq_left h.2,
    show t+((Flow36.cost (a+1)+(1+Flow36.cost (b+1)))+(a+1+(b+1)+12)) =
      t+Flow36.cost (a+1)+1+Flow36.cost (b+1)+(a+b+9)+5 by omega]
  exact five e

theorem marker (g : Good (k+1)) : Signal k (Flow54.start (k+1)) := by
  obtain ⟨p,q,h,d,e,y,w,m⟩ := Flow44.highest k (g k (by omega))
  have v := Decode49.anchor g.prev m h d e
  have z := (Flow44.arrived g.prev m h d e).time
  have a : Flow40.tests p q := ⟨y,w⟩
  rw [Flow40.advance h,ite_eq_left a,add_zero] at z
  rw [Flow54.start,←z]
  exact winning v h d a

theorem not_boot : ¬Signal (-1) 26 := by
  intro v
  exact Bool.false_ne_true ((show Flow41.square 21 (-1)=false by decide +kernel).symm.trans
    (v.2.2 21 (by decide) (by decide)))

end New18.Room.Flow59
#print axioms New18.Room.Flow59.entering
#print axioms New18.Room.Flow59.five
#print axioms New18.Room.Flow59.winning
#print axioms New18.Room.Flow59.marker
