import FlowReset58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


def rightEnd (p q : ℕ) := finish (ltape p) (z 2) (q+1) 0
def closing (p q : ℕ) :=
  L .E (z 2) (w (p+1+1) ++ (w (q+1) ++ false::rtape 2))

lemma descend_end (p q : ℕ) :
    Safe (rightEnd p (q+1)) (closing p q) (p+q+11) (-↑p-↑q-5) (-↑p-↑q-4) := by
  rw [show p+q+11=1+(1+(1+(1+(1+(1+(q+1+(1+(1+(p+1+1))))))))) by omega]
  let l := w (q+1+1) ++ false::ltape p
  apply pad
  apply via (Head.into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl l (z 2))
  apply via (Head.into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl (false::l) (z 1))
  apply via (Head.back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (false::false::l) [])
  apply via (Head.back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl (false::l) [true])
  apply via (Head.back (s:=.P) (a:=false) (b:=true) (t:=.P) rfl l [true,true])
  apply via (Head.back (s:=.P) (a:=true) (b:=false) (t:=.R) rfl
    (w (q+1) ++ false::ltape p) (rtape 2))
  apply via (Head.west .R rfl (q+1) (false::ltape p) (false::rtape 2))
  apply via (Head.into (s:=.R) (a:=false) (b:=true) (t:=.E) rfl (ltape p)
    (w (q+1) ++ false::rtape 2))
  apply via (Head.back (s:=.E) (a:=true) (b:=true) (t:=.E) rfl (true::ltape p)
    (w q ++ false::rtape 2))
  exact to_low (Head.west .E rfl (p+1+1) (z 2) (w (q+1) ++ false::rtape 2)) rfl
  · omega
  omega

lemma merge_visits (p : ℕ) (h : 2≤q) :
    journal (rightEnd p q) (-↑p-↑q-4) (p+q+12)=[(.E,false)] := by
  obtain ⟨q,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  have v := descend_end p q
  have w : journal (rightEnd p (q+1)) (-↑p-↑(q+1:ℕ)-4) (p+q+11)=[] :=
    absent fun i y => by have := v.2.2 i y;omega
  rw [show p+(q+1)+12=p+q+11+2 by omega,Contact36.join,w,List.nil_append,v.1,v.2.1,
    show -(p:ℤ)-↑(q+1:ℕ)-4-(-↑p-↑q-5)=0 by omega]
  rfl

theorem good_visits (h : 2≤p) (g : 2≤q) (y : Flow40.tests p q) :
    journal (pair p q) (-1) (Flow40.ticks p q) = repetitions (visits p) ++ [(.E,false)] ∧
    journal (pair p q) (-2) (Flow40.ticks p q) = [] := by
  have a := Flow36.cost_spec h y.1 [false] (rtape q)
  rw [at_pair] at a
  have b := Flow36.cost_spec g y.2 (ltape p) (z 2)
  have c := a.next ((Head.second p q).next b)
  have d : Box (pair p q) (pair (p+q) 2)
      ((Flow36.cost p+(1+Flow36.cost q))+(p+q+12)) 1 (-1) (p+q+5:ℤ) :=
    (c.next (Head.up g)).pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)
  rw [Flow40.ticks,ite_eq_left y.1,ite_eq_left y.2]
  refine ⟨?_,low_empty d (by omega)⟩
  have g0 := merge_visits p g
  unfold rightEnd at g0
  rw [split_run c,show (-1:ℤ)-((p+1)+(1+(q+1)))= -↑p-↑q-4 by omega,
    g0,split_run a,west_entry h,split_run (Head.second p q),
    low_empty (Head.second p q) (by omega),low_empty b (by omega)]
  simp

end New18.Room.Flow58
#print axioms New18.Room.Flow58.merge_visits
#print axioms New18.Room.Flow58.good_visits
