import ForkEnd
/-! Boundary dynamics once the right field has run out. The last
separator merges into the left field and only a single integer remains. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Fork.Budget
open Split (mark testTime)
variable {a : ℕ} {j : Labels a} {m : Machine a} (w : Rules j m)
variable {n p b : ℕ}

def solo (j : Labels a) (n : ℕ) (l r : Bits) :=
  R j.u.B (zero (n-1) (true::true::false::false::l)) (false::false::r)

include w

theorem reload (hn : 2≤n) (l r : Bits) :
    Go m (2*n+5)
      (L j.O (one (n+1) (false::false::l)) (false::false::r)) (solo j n l r) := by
  let x := false::false::l
  let y := false::false::r
  let t := one (n-1) y
  have scan := Go.sweepL w.o1 (n+1) x y
  rw [show n+1=n-1+2 by omega] at scan
  have u := Go.stepL w.o0 (false::l) (true::true::t)
  have v := Go.stepR w.p0 l (false::true::true::t)
  have c := Go.stepR w.d0 (false::l) (true::true::t)
  have d := Go.stepR w.c1 x (true::t)
  have e := Go.stepR w.mn (true::x) t
  have s := Go.sweepR w.br (n-1) (true::true::x) y
  rw [show n+1=n-1+2 by omega]
  exact ((((((scan.plus u).plus v).plus c).plus d).plus e).plus s).time (by omega)

theorem collapse (hp : 2≤p) (bad : ¬p.Prime) (l r : Bits) :
    Go m (testTime p+mark p+2+(2*(p+1)+5))
      (pair j p 0 l r) (solo j (p+1) l (false::r)) := by
  have d := (test w hp [] []).1
  have a : mark p≠0 := fun e => bad (d.zero.mp e)
  have b := d.proper
  have g := finishMark w (a:=mark p) (n:=p) (by omega) (by omega)
    (false::l) (true::false::false::r)
  let y := one (p+1) (false::false::l)
  have u := Go.stepR w.e0 y (true::false::false::r)
  have v := Go.stepL w.j1 (true::y) (false::false::r)
  exact (((leftTest w hp 0 l r).plus g).plus (u.plus v)).plus
    (reload w (n:=p+1) (by omega) l (false::r))

theorem boundary (hp : 5≤p) (odd : p%2=1) (bad : ¬p.Prime) (l r : Bits) :
    Run m (pair j p 1 l r) (solo j (p+2) l (false::r)) := by
  have even : ¬(p+1).Prime := by
    intro h
    have := Cut.primeEven h (by omega)
    omega
  exact ⟨_, (leftBad w (by omega) le_rfl bad l r).plus
    (collapse w (by omega) even l r)⟩

def rewindCost (n b : ℕ) := b+3+(2*n+5)

theorem rewind (hn : 2≤n) (pos : 0<b) (sm : b≤n) (l r : Bits) :
    Go m (rewindCost n b) (gate j n b (false::l) (false::r)) (solo j n l r) := by
  let y := one (n+1) (false::false::l)
  have g := finishMark w pos sm (false::l) (false::r)
  have u := Go.stepR w.e0 y (false::r)
  have v := Go.stepL w.j0 (true::y) r
  have t := Go.stepL w.j1 y (false::r)
  exact (g.plus ((u.plus v).plus t)).plus (reload w hn l r)

theorem cycle (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go m (testTime n+rewindCost n (mark n)) (solo j n l r) (solo j n l r) := by
  obtain ⟨d,g⟩ := test w hn (false::l) (false::r)
  have a : mark n≠0 := fun e => bad (d.zero.mp e)
  have b := d.proper
  exact g.plus (rewind w hn (by omega) (by omega) l r)

theorem grow (hn : 3≤n) (odd : n%2=1) (pr : n.Prime) (l r : Bits) :
    Go m (testTime n+shortCost n+rewindCost (n+2) 1)
      (solo j n l (false::false::r)) (solo j (n+2) l r) := by
  obtain ⟨d,g⟩ := test w pr.two_le (false::l) (false::false::false::r)
  rw [d.zero.mpr pr] at g
  exact (g.plus (shortSide w hn odd (false::l) r)).plus
    (rewind w (by omega) (by decide) (by omega) l r)

end TM17.Fork.Budget
#print axioms TM17.Fork.Budget.boundary
#print axioms TM17.Fork.Budget.cycle
#print axioms TM17.Fork.Budget.grow
