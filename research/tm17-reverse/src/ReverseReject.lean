import ReverseCore
/-! Rightward recovery of marker bits followed by a leftward scan.
Only the right-hand failure uses C1. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Reverse
open Split (mark)
variable (g : Bool) {n p q a : ℕ}

theorem finish (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go (table g) a (gate n a l r)
      (R 4 (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let b := n-(i+1)+1
  have u := Go.stepR (show act (table g) 3 true=some (true,true,4) by cases g <;> rfl)
    (one b (false::l)) (one i (false::r))
  have v := Go.sweepR (show act (table g) 4 true=some (true,true,4) by cases g <;> rfl)
    i (one (b+1) (false::l)) (false::r)
  have path := u.plus v
  unfold one at path
  rw [rep_add,show i+(b+1)=n+1 by unfold b;omega] at path
  exact path.time (by omega)

theorem back (hp : 1≤p) (q : ℕ) (l r : Bits) :
    Go (table g) (p+2)
      (L 14 (false::one (p+1) (false::false::false::l)) (one (q+1) (false::false::r)))
      (point (p-1) (q+1) l r) := by
  let x := false::false::false::l
  let y := one (q+1) (false::false::r)
  have u : Go (table g) 2 (L 14 (false::one (p+1) x) y)
      (L 15 (one p x) (false::true::y)) := by cases g <;> rfl
  have v := Go.sweepL (show act (table g) 15 true=some (true,false,15) by cases g <;> rfl)
    p x (false::true::y)
  unfold point
  rw [show p-1+1=p by omega]
  exact (u.plus v).time (by omega)

theorem moveLeft (hp : 1≤p) (q : ℕ) (l r : Bits) :
    Go (table g) (p+4) (join p q l r) (point (p-1) (q+1) l r) := by
  have u : Go (table g) 2 (join p q l r)
      (L 14 (false::one (p+1) (false::false::false::l)) (one (q+1) (false::false::r))) :=
    by cases g <;> rfl
  exact (u.plus (back g hp q l r)).time (by omega)

theorem rewind (l r : Bits) (b : ℕ) :
    Go (table g) (b+4)
      (R 4 (one (b+1) l) (false::false::r))
      (L 14 l (one (b+1) (false::false::r))) := by
  have u : Go (table g) 4 (R 4 (one (b+1) l) (false::false::r))
      (L 14 (one b l) (true::false::false::r)) := by cases g <;> rfl
  have v := Go.sweepL (show act (table g) 14 true=some (true,false,14) by cases g <;> rfl)
    b l (true::false::false::r)
  rw [rep_push] at v
  exact (u.plus v).time (by omega)

theorem leftBad (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table g) (testCost p+mark p+(p+4))
      (point p q l r) (point (p-1) (q+1) l r) := by
  have d := marker hp
  have a : mark p≠0 := fun e => bad (d.zero.mp e)
  have b := d.proper
  have path := finish g (a:=mark p) (n:=p) (by omega) (by omega)
    (false::false::l) (one (q+1) (false::false::r))
  exact ((leftTest g hp q l r).plus path).plus (moveLeft g (by omega) q l r)

theorem rightBad (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (table g) (testCost p+testCost q+mark q+(q+4)+(p+2))
      (point p q l r) (point (p-1) (q+1) l r) := by
  have d := marker hq
  have a : mark q≠0 := fun e => bad (d.zero.mp e)
  have b := d.proper
  let x := one (p+1) (false::false::false::l)
  have path := finish g (a:=mark q) (n:=q) (by omega) (by omega) x (false::r)
  have here := ((secondTest g hp hq l r).plus path).plus (rewind g (false::x) r q)
  exact here.plus (back g hp.pos q l r)

def rejectCost (p q : ℕ) := if p.Prime then
  testCost p+testCost q+mark q+(q+4)+(p+2) else testCost p+mark p+(p+4)

theorem reject (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Go (table g) (rejectCost p q) (point p q l r) (point (p-1) (q+1) l r) := by
  unfold rejectCost
  split
  · rename_i a
    exact rightBad g a hq (fun b => bad ⟨a,b⟩) l r
  rename_i a
  exact leftBad g hp a q l r

end TM17.Reverse
#print axioms TM17.Reverse.leftBad
#print axioms TM17.Reverse.rightBad
#print axioms TM17.Reverse.reject
