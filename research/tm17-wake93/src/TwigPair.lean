import TwigCore
/-! A composite retreats one cell and attaches it to the field on its right. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Twig
open Split (mark testTime)
variable {n a p q : ℕ}

def rewindTime (n a : ℕ) := n-a+3

theorem rewind (ha : 0<a) (hn : a≤n) (h : 2≤n) (l r : Bits) :
    Go machine (rewindTime n a) (gate n a (false::l) r)
      (front (n-1) l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let m := n-(i+1)+1
  let y := one (i+1) (false::r)
  have u : Go machine 1 (gate n (i+1) (false::l) r)
      (L 14 (zero m (true::false::l)) y) := rfl
  have scan := Go.sweepL (show act machine 14 false=some (true,false,14) from rfl)
    m (true::false::l) y
  unfold y one at scan
  rw [rep_add,show m+(i+1)=n-1+2 by unfold m;omega] at scan
  have v : Go machine 1
      (L 14 (true::false::l) (one (n-1+2) (false::r))) (front (n-1) l r) := rfl
  exact ((u.plus scan).plus v).time (by unfold rewindTime m;omega)

theorem positive (hn : 2≤n) (bad : ¬n.Prime) : 0<mark n ∧ mark n≤n := by
  have f := (test hn [] []).1
  have nz : mark n≠0 := fun e => bad (f.zero.mp e)
  have := f.proper
  omega

def dropTime (n : ℕ) := testTime n + rewindTime n (mark n)
theorem retract (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go machine (dropTime n) (entry n l r) (front (n-1) l r) := by
  obtain ⟨nz,bd⟩ := positive hn bad
  exact (checkEntry hn l r).plus (rewind nz bd hn l r)

def leftTime (p : ℕ) := dropTime p + (p-1+3)
theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go machine (leftTime p) (point p q l r) (point (p-1) (q+1) l r) :=
  (retract hp bad l _).plus (start (by omega : 1≤p-1) l _)

theorem primeExit (hp : p.Prime) (l r : Bits) :
    Go machine (testTime p) (entry p l r) (gate p 0 (false::l) r) := by
  have g := checkEntry hp.two_le l r
  rw [(test hp.two_le l r).1.zero.mpr hp] at g
  exact g

theorem next (hp : p.Prime) (q : ℕ) (l r : Bits) :
    Go machine (testTime p+1) (point p q l r) (front q (frame p l) (false::r)) :=
  (primeExit hp l _).plus (show Go machine 1
    (gate p 0 (false::l) (one (q+2) (false::false::r)))
    (front q (frame p l) (false::r)) from rfl)

def bothTime (p q : ℕ) := testTime p+1+(q+3)+testTime q
theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r) (accepted p q l r) :=
  ((next hp q l r).plus (start (by have := hq.two_le;omega : 1≤q) _ _)).plus
    (primeExit hq _ _)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (testTime p+1+(q+3)+dropTime q) (point p q l r)
      (front (q-1) (frame p l) (true::false::r)) :=
  ((next hp q l r).plus (start (by omega : 1≤q) _ _)).plus (retract hq bad _ _)

end TM17.Twig
#print axioms TM17.Twig.rewind
#print axioms TM17.Twig.leftComposite
#print axioms TM17.Twig.rightComposite
#print axioms TM17.Twig.doublePrime
