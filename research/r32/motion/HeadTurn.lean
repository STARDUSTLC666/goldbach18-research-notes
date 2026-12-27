import HeadControl
/-! A successful turn is split immediately before the final two steps
right. All other trial paths stop at or before that displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 12000
namespace New18.Head
open Control
open Tick (turn key blockCost layer)

variable {p q n m t : ℕ} {x y z' : Conf} {d l u : ℤ}

lemma Box.fits (a : Box x y t d l u) (h : m≤t) : l≤shift x m ∧ shift x m≤u :=
  a.paths _ _ ⟨le_rfl,le_rfl⟩ _ h

lemma Box.later (a : Box x y t d l u) (j : ℕ) :
    shift x (t+j) = d+shift y j := by rw [shift_add,a.net,a.reach]

def Closes (x : Conf) (n t : ℕ) :=
  ∃ s y, t=s+(n+12) ∧ Box x y s (n+3:ℤ) (-2) (n+3:ℤ) ∧
    Box y (pair n 2) (n+12) (-n-2:ℤ) (-n-4:ℤ) 2 ∧
    shift y 1=1 ∧ shift y 2=2

theorem Closes.box (g : Closes x n t) : Box x (pair n 2) t 1 (-2) (n+5:ℤ) := by
  obtain ⟨s,y,rfl,a,b,_⟩ := g
  exact (a.next b).pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)

theorem Closes.prepend (a : Box x y m 0 (-2) (n+3:ℤ)) (g : Closes y n t) :
    Closes x n (m+t) := by
  obtain ⟨s,z,rfl,b,c,f⟩ := g
  exact ⟨m+s,z,(Nat.add_assoc ..).symm,(a.next b).pad (by omega)
    (by intros;repeat' apply And.intro;all_goals omega),c,f⟩

theorem turn_pass (hp : p.Prime) (hq : q.Prime) :
    Closes (pair p q) (p+q) (turn p q) := by
  have a := (block [false] (rtape q) p hp.two_le).1 hp
  have b := (block (ltape p) (z 2) q hq.two_le).1 hq
  rw [at_pair] at a
  unfold turn
  rw [ite_eq_left hp,ite_eq_left hq]
  refine ⟨blockCost p+(1+blockCost q),finish (ltape p) (z 2) (q+1) 0,by omega,?_,?_,?_,?_⟩
  exact (a.next ((second p q).next b)).pad (by omega)
    (by intros;repeat' apply And.intro;all_goals omega)

  exact (up (p:=p) hq.two_le).pad (by omega) (by intros;exact ⟨by omega,by omega⟩)
  all_goals rfl

theorem turn_fail (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    Box (pair p q) (pair (p-1) (q+1)) (turn p q) 0 (-2) (p+q+3:ℤ) := by
  have a := block [false] (rtape q) p hp
  have b := block (ltape p) (z 2) q hq
  rw [at_pair] at a
  unfold turn
  by_cases lp : p.Prime
  · have rq : ¬q.Prime := fun v => bad ⟨lp,v⟩
    obtain ⟨c,e,h⟩ := b.2 rq
    rw [ite_eq_left lp,ite_eq_right rq]
    apply Trace.pad
    apply Trace.next (a.1 lp)
    apply Trace.next (second p q)
    apply Trace.next h
    apply Trace.next (rewind_right p (key q) c)
    rw [e]
    exact down hp
    · omega
    intro i j h1 h2
    repeat' apply And.intro
    all_goals omega
  rw [ite_eq_right lp]
  obtain ⟨c,e,h⟩ := a.2 lp
  apply Trace.pad
  apply Trace.next h
  apply Trace.next (rewind [false] (rtape q) (key p) c)
  rw [e]
  exact down hp
  · omega
  intro i j h1 h2
  repeat' apply And.intro
  all_goals omega

theorem trial_edge (hp : p.Prime) (hq : 2≤q) :
    ∃ t≤turn p q, shift (pair p q) t = (p+q+3:ℤ) := by
  have a := (block [false] (rtape q) p hp.two_le).1 hp
  rw [at_pair] at a
  have b := right (Motion.initialRight (ltape p) (z 2) hq)
  refine ⟨blockCost p+(1+(q+1)),?_,?_⟩
  · rw [turn,ite_eq_left hp,blockCost,blockCost];omega
  rw [a.later,(second p q).later,b.net]
  omega
end New18.Head
#print axioms New18.Head.turn_pass
#print axioms New18.Head.turn_fail
#print axioms New18.Head.trial_edge
