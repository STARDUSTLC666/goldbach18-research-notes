import OverlapRun
/-!
The p=3 exit on the unmodified R84 table. The remaining bits
form a contiguous run and trigger a full trial forever.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Overlap
open Split (mark testTime trialCost)

variable {n p q a u : ℕ}

def period (n : ℕ) := 2*n+10+testTime n+mark n

theorem positive (n : ℕ) : 0<period n := by unfold period;omega

def anchor (n : ℕ) (l r : Bits) := scan n (false::l) (false::r)

theorem circuit (hn : 4≤n) (he : 2∣n) (l r : Bits) :
    Go board (period n) (anchor n l r) (anchor n l r) := by
  have back := home (by omega : 3≤n+1) l (false::r)
  have start : iterate board (anchor n l r) 4 =
      iterate board (returning (n+1) (false::l) (false::r)) 1 := rfl
  have g : Go board (3+(2*(n+1)+5)) (anchor n l r) (focus (n+1-1) (false::l) (false::r)) := by
    have eq (k : ℕ) : iterate board (anchor n l r) (4+k) =
        iterate board (returning (n+1) (false::l) (false::r)) (1+k) := by
      induction k with
      | zero => exact start
      | succ k ih =>
        change (iterate board (anchor n l r) (4+k)).bind (finiteStep board)=
          (iterate board (returning (n+1) (false::l) (false::r)) (1+k)).bind (finiteStep board)
        rw [ih]
    unfold Go
    rw [show 3+(2*(n+1)+5)=4+(2*(n+1)+4) by omega,eq,show 1+(2*(n+1)+4)=2*(n+1)+5 by omega]
    exact back
  rw [Nat.add_sub_cancel] at g
  have h := g.plus (primeTest (by omega : 2≤n) (false::l) (false::r))
  have m := (test (by omega : 2≤n) l r).1
  have nz : mark n≠0 := fun e => (Nat.prime_def_lt'.mp (m.zero.mp e)).2 2
    (by decide) (by omega) he
  have := m.proper
  obtain ⟨a,e⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
  rw [e] at h
  exact (h.plus (locate (show a+1≤n by omega) _ _)).time (by unfold period;omega)

def opening (q u : ℕ) (l r : Bits) :=
  L (k:=17) 9 (false::false::l) (true::zero (u+1) (one (q+2) (false::false::r)))

theorem primeCounter (q u : ℕ) (l r : Bits) :
    Go board (2*q+2*u+14) (opening q u l r)
      (counter 0 q (u+2) 0 (false::l) (false::r)) := by
  let x := true::false::false::l
  let y := one (q+2) (false::false::r)
  have start : Go board 4 (opening q u l r) (R 11 x (zero (u+1) y)) := rfl
  have f := Go.sweepR (show act board 11 false=some (false,true,11) from rfl)
    (u+1) x y
  let z := false::zero (u+1) x
  have turn : Go board 3 (R 11 (zero (u+1) x) y) (R 1 z (one (q+1) (false::false::r))) := rfl
  have h := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    (q+1) z (false::false::r)
  have end1 : Go board 2 (R 1 (one (q+1) z) (false::false::r))
      (back 0 q (u+1) 0 (false::l) (false::r)) := rfl
  have path := (((start.plus f).plus turn).plus h).plus end1
  exact (path.plus (returnSweep 0 q (u+1) 0 (false::l) (false::r))).time (by omega)

def warm (q u : ℕ) := 2*q+2*u+14+(q-1+(u+2)+4)+trialCost (q-1) (u+2)+cap (q+u+3) (q-1)

theorem enter (hq : 2≤q) (he : 2∣q+u+3) (l r : Bits) :
    Go board (warm q u) (opening q u l r) (anchor (q+u+3) l r) := by
  have g := primeCounter q u l r
  have retry0 := retry 0 (q-1) (u+2) (false::l) (false::r)
  rw [Nat.zero_add,show q-1+1=q by omega] at retry0
  obtain ⟨a,⟨dv,bd,high⟩,gateOut⟩ :=
    bounded (q-1) (u+2) (q+u+3) (by omega) (false::l) (false::r)
  have pos : 0<a := by
    by_contra! bad
    exact high 2 (by omega) (by omega) he
  have f := (g.plus retry0).plus gateOut
  rw [warm,capUnique dv bd high]
  obtain ⟨j,rfl⟩ : ∃ j,a=j+1 := ⟨a-1,by omega⟩
  exact f.plus (locate (by omega) _ _)

def edgeCost (p q : ℕ) := bothTime p q+mark q+(4+q+2)

theorem approach (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go board (edgeCost p q) (pair p q l r)
      (returning (p-2) (false::l) (one (q+2) (false::false::r))) := by
  have m := (test hq l r).1
  have nz : mark q≠0 := fun h => bad (m.zero.mp h)
  have := m.proper
  have h := hp.two_le
  have g := right hp hq l r
  unfold west at g
  rw [show p-1=p-2+1 by omega] at g
  obtain ⟨u,e⟩ : ∃ u,mark q=u+1 := ⟨mark q-1,by omega⟩
  have a := locate (show u+1≤q by omega) (one (p-2+1) (false::false::l)) (false::r)
  rw [←e] at a
  exact (g.plus a).plus (around (p-2) q l r)

theorem edgeThree (hq : 2≤q) (bad : ¬q.Prime) (he : 2∣3+q) (l r : Bits) :
    Go board (edgeCost 3 q+1+warm q 0) (pair 3 q l r) (anchor (3+q) l r) := by
  have g := approach (by decide : Nat.Prime 3) hq bad l r
  have f : Go board 1 (returning 1 (false::l) (one (q+2) (false::false::r)))
      (opening q 0 l r) := rfl
  rw [show 3+q=q+0+3 by omega]
  exact (g.plus f).plus (enter hq (by omega) l r)

end TM17.Overlap
#print axioms TM17.Overlap.circuit
#print axioms TM17.Overlap.primeCounter
#print axioms TM17.Overlap.edgeThree

