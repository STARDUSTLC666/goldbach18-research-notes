import CascadeUp
/-! Left-composite reductions. The return sweep adapts RelayGuard.lean
from Relay17 by STARDUSTLC666 (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Cascade
open Split (testTime trialCost mark)
variable {a n p q : ℕ}

def scan (n : ℕ) (l r : Bits) := R (k:=17) 4 (zero (n+1) (true::l)) (true::r)
def returnWord (p : ℕ) (l r : Bits) := L (k:=17) 9 (zero p (true::l)) (true::r)
def focus (p : ℕ) (l r : Bits) := R (k:=17) 1 (zero (p-1) (true::false::true::l)) (true::r)

theorem locate (ha : a+1 ≤ n) (l r : Bits) :
    Go board (a+1) (gate n (a+1) l r) (scan n l r) := by
  let x := zero (n-(a+1)+1) (true::l)
  have shift : Go board 1 (gate n (a+1) l r)
      (R 4 (false::x) (zero a (true::r))) := rfl
  have sweep := Go.sweepR (show act board 4 false=some (false,true,4) from rfl)
    a (false::x) (true::r)
  change Go board _ _ (R 4 (zero a (zero (n-(a+1)+1+1) (true::l))) _) at sweep
  unfold zero at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)


theorem reset (hp : 3≤p) (l r : Bits) :
    Go board (2*p+3) (returnWord p l r) (focus (p-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+3 := ⟨p-3,by omega⟩
  have sweep := Go.sweepL (show act board 9 false=some (false,false,9) from rfl)
    (k+3) (true::l) (true::r)
  have turn : Go board 6 (L 9 (true::l) (zero (k+3) (true::r)))
      (R 1 (false::true::false::true::l) (zero k (true::r))) := rfl
  have home := Go.sweepR (show act board 1 false=some (false,true,1) from rfl)
    k (false::true::false::true::l) (true::r)
  rw [rep_push] at home
  exact ((sweep.plus turn).plus home).time (by omega)


theorem bounce (hn : 3≤n) (pos : 0<a) (bd : a≤n) (l r : Bits) :
    Go board (a+2*n+5) (gate n a l r) (focus (n-1) l (false::r)) := by
  obtain ⟨u,rfl⟩ : ∃ u,a=u+1 := ⟨a-1,by omega⟩
  have shift : Go board 2 (scan n l r) (returnWord n l (false::r)) := rfl
  exact (((locate bd l r).plus shift).plus (reset hn l _)).time (by omega)

theorem complete (hn : 2≤n) (l r : Bits) :
    Go board (testTime n) (focus n l r) (gate n (mark n) l r) := by
  have g := (test hn l r).2
  unfold trial at g
  rw [show n-2+1=n-1 by omega] at g
  exact g

def downTime (n : ℕ) := testTime n+(mark n+2*n+5)

theorem lower (hn : 3≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go board (downTime n) (focus n l r) (focus (n-1) l (false::r)) := by
  have m := (test (by omega : 2≤n) l r).1
  have nz : mark n≠0 := fun h => bad (m.zero.mp h)
  have := m.proper
  exact (complete (by omega : 2≤n) l r).plus
      (bounce hn (by omega : 0<mark n) (by omega) l r)

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go board (downTime p) (pair p q l r) (pair (p-1) (q+1) l r) :=
  lower hp bad l (zero (q+1) (true::true::r))

theorem rightComposite (hp : p.Prime) (hq : 3≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go board (testTime p+(q+4)+downTime q)
      (pair p q l r) (focus (q-1) (zero (p+1) (true::l)) (false::true::r)) := by
  have g := left hp.two_le q l r
  rw [(test hp.two_le [] []).1.zero.mpr hp] at g
  have right0 := rightEntry p (by omega : 2≤q) l r
  unfold trial at right0
  rw [show q-2+1=q-1 by omega] at right0
  exact (g.plus right0).plus (lower hq bad _ _)

def advanceTime (p q a : ℕ) :=
  bothTime p q+10+trialCost (q-2) p+(a+2*(p+q)+5)

theorem cross (hp : p.Prime) (hq : q.Prime) (hr : 3≤q)
    (he : 2 ∣ p+q) (l r : Bits) :
    ∃ a, 0<a ∧ a≤q-2 ∧ a+1 ∣ p+q ∧
      (∀ d, a+1<d → d≤q-1 → ¬d ∣ p+q) ∧
      Go board (advanceTime p q a)
        (pair p q l (false::false::r)) (pair (p+q-1) 3 l r) := by
  obtain ⟨a,x,y,d,m,g⟩ := nextComposite hp hq hr he l r
  exact ⟨a,x,y,d,m,g.plus (bounce (by omega : 3≤p+q) x (by omega) _ _)⟩

theorem success (hp : p.Prime) (hq : q.Prime) (hr : 3≤q)
    (he : 2 ∣ p+q) (l r : Bits) :
    Run1 board (pair p q l (false::false::r)) (pair (p+q-1) 3 l r) := by
  obtain ⟨a,_,_,_,_,g⟩ := cross hp hq hr he l r
  exact Run1.ofGo (by unfold advanceTime;omega : 0<advanceTime p q a) g

end TM17.Cascade
#print axioms TM17.Cascade.lower
#print axioms TM17.Cascade.leftComposite
#print axioms TM17.Cascade.rightComposite
#print axioms TM17.Cascade.cross
#print axioms TM17.Cascade.success
