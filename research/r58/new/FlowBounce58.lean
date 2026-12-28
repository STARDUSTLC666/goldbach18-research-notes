import FlowJoin58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


lemma on_left (hp : 2 ≤ p) (v : ¬Free p) (q : ℕ) :
    journal (pair p q) (-1) (lag p) = repetitions (visits p) ++ [(.Q,false)] ∧
    journal (pair p q) (-2) (lag p)=[] := by
  obtain ⟨j,b,_,a,y⟩ := Flow40.blocked_clock [false] (rtape q) hp v
  rw [at_pair] at y
  rw [lag,←a]
  constructor
  · rw [split_run y,west_entry hp,show (-1:ℤ)-j= -(j:ℤ)-1 by omega,q_pass]
  have d := Head.rewind [false] (rtape q) j b
  rw [split_run y,low_empty y (by omega),low_last d (by omega) _ (by omega)]
  rfl

lemma on_both (hp : 2≤p) (hq : 2≤q) (u : Free p) (v : ¬Free q) :
    journal (pair p q) (-1) (gate p + lag q + (p+2)) =
      repetitions (visits p) ++ [(.Q,false)] ∧
    journal (pair p q) (-2) (gate p + lag q + (p+2))=[] := by
  have y := to_second hp u q
  have s := (rewind_end (ltape p) (z 2) hq v).1
  change Box (rightBlock p q) (finish [false] (rtape q) p 1) (lag q) (-2) (-2) (q+1:ℤ) at s
  have a := Flow36.cost_spec hp u [false] (rtape q)
  rw [at_pair] at a
  have f : journal (pair p q) (-1) (gate p) = repetitions (visits p) := by
    rw [gate,split_run a,west_entry hp,low_empty (Head.second p q) (by omega),List.append_nil]
  constructor
  · rw [split_run (y.next s),split_run y,f,low_empty s (by omega),List.append_nil,
      show (-1:ℤ)-((p+2)+ -2)= -(p:ℤ)-1 by omega]
    exact congrArg _ (q_pass [false] (rtape q) p 0)
  have z := Head.rewind [false] (rtape q) p 0
  rw [split_run (y.next s),split_run y,low_empty y (by omega),low_empty s (by omega),
    low_last z (by omega) _ (by omega)]
  rfl

def missWord (p : ℕ) : List Token :=
  repetitions (visits p) ++ [(.Q,false),(.O,false),(.R,false),(.E,true),(.J,true)]

theorem miss_visits (hp : 2≤p) (hq : 2≤q) (v : ¬Flow40.tests p q) :
    journal (pair p q) (-1) (Flow40.ticks p q)=missWord p ∧
    journal (pair p q) (-2) (Flow40.ticks p q)=[(.D,false),(.E,false)] := by
  have y := reset_box hp hq v
  have w : journal (pair p q) (-1) (Flow41.delay p q) = repetitions (visits p) ++ [(.Q,false)] ∧
      journal (pair p q) (-2) (Flow41.delay p q)=[] := by
    unfold Flow41.delay
    split
    · rename_i a
      exact on_both hp hq a (fun h => v ⟨a,h⟩)
    exact on_left hp (by assumption) q
  rw [Flow41.ending p q v,split_run y,split_run y,w.1,w.2,
    show (-1:ℤ)- -2=1 by decide,sub_self,(down_visits hp q).1,(down_visits hp q).2]
  simp only [List.append_assoc]
  exact ⟨rfl,rfl⟩

end New18.Room.Flow58
#print axioms New18.Room.Flow58.on_left
#print axioms New18.Room.Flow58.on_both
#print axioms New18.Room.Flow58.miss_visits
