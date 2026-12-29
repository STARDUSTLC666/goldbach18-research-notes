import ForkCore
/-! Both composite exits lead to the same state E on the divider.
There is no dependence on which proper divisor was found. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Fork
open Split (mark testTime)
variable {k : ℕ} {j : Labels k} {m : Machine k} (w : Rules j m)
variable {n p q a : ℕ}
include w

theorem finishMark (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go m a (gate j n a l r)
      (R j.E (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let b := n-(i+1)+1
  have u := Go.stepR w.d1 (one b (false::l)) (one i (false::r))
  have v := Go.sweepR w.e1 i (one (b+1) (false::l)) (false::r)
  have g := u.plus v
  unfold one at g
  rw [rep_add,show i+(b+1)=n+1 by unfold b;omega] at g
  exact g.time (by omega)

theorem across (p : ℕ) (ha : 0<a) (hq : a≤q) (l r : Bits) :
    Go m (a+q+6) (right j p q a l r) (join j p q l r) := by
  let l' := one p (false::false::l)
  let x := false::true::l'
  let y := one (q+1) x
  have g := finishMark w ha hq (true::l') (false::r)
  have u := Go.stepR w.e0 y (false::r)
  have v := Go.stepL w.j0 (true::y) r
  have t := Go.stepL w.j1 y (false::r)
  have s := Go.sweepL w.o1 (q+1) x (false::false::r)
  have a0 := Go.stepL w.o0 (true::l') (one (q+1) (false::false::r))
  have a1 := Go.stepR w.p1 l' (false::one (q+1) (false::false::r))
  exact ((((((g.plus u).plus v).plus t).plus s).plus a0).plus a1).time (by omega)

theorem roll (p : ℕ) (hq : 1≤q) (l r : Bits) :
    Go m (2*p+9) (join j p q l r) (pair j (p+1) (q-1) l r) := by
  let x := false::false::l
  let y := one q (false::false::r)
  have u := Go.stepR w.e0 (one (p+1) x) (true::y)
  have v := Go.stepL w.j1 (one (p+2) x) y
  have scan := Go.sweepL w.o1 (p+2) x (false::y)
  let t := one p (false::y)
  have a := Go.stepL w.o0 (false::l) (true::true::t)
  have b := Go.stepR w.p0 l (false::true::true::t)
  have c := Go.stepR w.d0 (false::l) (true::true::t)
  have d := Go.stepR w.c1 x (true::t)
  have e := Go.stepR w.mn (true::x) t
  have s := Go.sweepR w.br p (true::true::x) (false::y)
  have out := (((((((u.plus v).plus scan).plus a).plus b).plus c).plus d).plus e).plus s
  unfold pair
  rw [show q-1+1=q by omega]
  exact out.time (by omega)

theorem leftBad (hp : 2≤p) (hq : 1≤q) (bad : ¬p.Prime) (l r : Bits) :
    Go m (testTime p+mark p+(2*p+9))
      (pair j p q l r) (pair j (p+1) (q-1) l r) := by
  have d := (test w hp [] []).1
  have a : mark p≠0 := fun e => bad (d.zero.mp e)
  have b := d.proper
  have g := finishMark w (a:=mark p) (n:=p) (by omega) (by omega)
    (false::l) (one (q+1) (false::false::r))
  exact ((leftTest w hp q l r).plus g).plus (roll w p hq l r)

theorem rightBad (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go m (testTime p+(q+2)+testTime q+(mark q+q+6)+(2*p+9))
      (pair j p q l r) (pair j (p+1) (q-1) l r) := by
  have d := (test w hq [] []).1
  have a : mark q≠0 := fun e => bad (d.zero.mp e)
  have b := d.proper
  have g := across w p (a:=mark q) (q:=q) (by omega) (by omega) l r
  exact ((secondTest w hp hq l r).plus g).plus (roll w p (by omega) l r)

def rejectCost (p q : ℕ) := if p.Prime then
  testTime p+(q+2)+testTime q+(mark q+q+6)+(2*p+9)
  else testTime p+mark p+(2*p+9)

theorem reject (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Go m (rejectCost p q) (pair j p q l r) (pair j (p+1) (q-1) l r) := by
  unfold rejectCost
  split
  · rename_i a
    exact rightBad w a hq (fun b => bad ⟨a,b⟩) l r
  rename_i a
  exact leftBad w hp (by omega) a l r

end TM17.Fork
#print axioms TM17.Fork.leftBad
#print axioms TM17.Fork.rightBad
#print axioms TM17.Fork.reject
