import RelayCore
/-! One fixed 17-state table. Both composite cases return to the
same lower input until the final p=2 case, which enters a drift. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Relay
open Split (mark testTime)
variable (o : Hole)
variable {a n p q : ℕ}

def scan (n : ℕ) (l r : Bits) := R (k:=17) 4 (zero (n+1) (true::l)) (true::r)
def returnWord (p : ℕ) (l r : Bits) := L (k:=17) 9 (zero p (true::l)) (true::r)
def focus (p : ℕ) (l r : Bits) := R (k:=17) 1 (zero (p-1) (true::false::true::l)) (true::r)
def ready (p q : ℕ) (l r : Bits) := scan q (zero (p+1) (true::l)) (true::r)

theorem locate (ha : a+1 ≤ n) (l r : Bits) :
    Go (table o) (a+1) (gate n (a+1) l r) (scan n l r) := by
  let x := zero (n-(a+1)+1) (true::l)
  have shift : Go (table o) 1 (gate n (a+1) l r)
      (R 4 (false::x) (zero a (true::r))) := rfl
  have sweep := Go.sweepR (show act (table o) 4 false=some (false,true,4) from rfl)
    a (false::x) (true::r)
  change Go (table o) _ _ (R 4 (zero a (zero (n-(a+1)+1+1) (true::l))) _) at sweep
  unfold zero at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)

theorem skipMiddle (p q : ℕ) (l r : Bits) :
    Go (table o) (q+2) (scan p l (zero (q+1) (true::true::r))) (ready p q l r) := by
  let x := true::zero (p+1) (true::l)
  let y := true::true::r
  have start : Go (table o) 2 (scan p l (zero (q+1) y)) (R 4 (false::x) (zero q y)) := rfl
  have g := Go.sweepR (show act (table o) 4 false=some (false,true,4) from rfl) q (false::x) y
  rw [rep_push] at g
  exact (start.plus g).time (by omega)

theorem terminal (p q : ℕ) (l r : Bits) :
    Go (table o) (q+6) (ready p q l r)
      (returnWord p l (zero (q+2) (true::true::r))) := by
  let x := true::zero (p+1) (true::l)
  let y := true::true::r
  have turn : Go (table o) 3 (ready p q l r) (L 15 (zero (q+1) x) y) := rfl
  have sweep := Go.sweepL (show act (table o) 15 false=some (false,false,15) from rfl)
    (q+1) x y
  have shift : Go (table o) 2 (L 15 x (zero (q+1) y)) (returnWord p l (zero (q+2) y)) := rfl
  exact ((turn.plus sweep).plus shift).time (by omega)

theorem reset (hp : 3≤p) (l r : Bits) :
    Go (table o) (2*p+3) (returnWord p l r) (focus (p-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+3 := ⟨p-3,by omega⟩
  have sweep := Go.sweepL (show act (table o) 9 false=some (false,false,9) from rfl)
    (k+3) (true::l) (true::r)
  have turn : Go (table o) 6 (L 9 (true::l) (zero (k+3) (true::r)))
      (R 1 (false::true::false::true::l) (zero k (true::r))) := rfl
  have home := Go.sweepR (show act (table o) 1 false=some (false,true,1) from rfl)
    k (false::true::false::true::l) (true::r)
  rw [rep_push] at home
  exact ((sweep.plus turn).plus home).time (by omega)

theorem finish (hp : 3≤p) (q : ℕ) (l r : Bits) :
    Go (table o) (q+6+(2*p+3)) (ready p q l r) (pair (p-1) (q+1) l r) :=
  (terminal o p q l r).plus (reset o hp _ _)

def leftTime (p q : ℕ) := testTime p + mark p + (q+2) + (q+6+(2*p+3))
def bothTime (p q : ℕ) := testTime p + (q+4) + testTime q
def rightTime (p q : ℕ) := bothTime p q + mark q + (q+6+(2*p+3))

theorem advance (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go (table o) (mark n) (gate n (mark n) l r) (scan n l r) := by
  have f := (test o hn l r).1
  have nz : mark n ≠ 0 := fun h => bad (f.zero.mp h)
  have lt := f.proper
  obtain ⟨a,eq⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
  rw [eq]
  exact locate o (by omega) l r

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table o) (leftTime p q) (pair p q l r) (pair (p-1) (q+1) l r) :=
  (((left o (by omega : 2≤p) q l r).plus (advance o (by omega : 2≤p) bad _ _)).plus (skipMiddle o p q l r)).plus (finish o hp q l r)

theorem rightComposite (large : 3≤p) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (table o) (rightTime p q) (pair p q l r) (pair (p-1) (q+1) l r) :=
  ((right o hp hq l r).plus (advance o hq bad _ _)).plus (finish o large q l r)

def accepted (p q : ℕ) (l r : Bits) :=
  gate q 0 (zero (p+1) (true::l)) (true::r)

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table o) (bothTime p q) (pair p q l r) (accepted p q l r) := by
  have h := right o hp hq.two_le l r
  rw [(test o hq.two_le l r).1.zero.mpr hq] at h
  exact h

theorem reject (hp : 3≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    ∃ t, 0<t ∧ Go (table o) t (pair p q l r) (pair (p-1) (q+1) l r) := by
  by_cases a : p.Prime
  · exact ⟨rightTime p q,by unfold rightTime;omega,rightComposite o hp a hq (fun b => bad ⟨a,b⟩) l r⟩
  exact ⟨leftTime p q,by unfold leftTime;omega,leftComposite o hp a q l r⟩

def lost (q : ℕ) (l r : Bits) := L (k:=17) 9 l (true::zero (q+6) (true::true::r))

theorem exhaust (q : ℕ) (l r : Bits) :
    Go (table o) (2*q+26)
      (returnWord 2 (false::l) (zero (q+2) (true::true::r))) (lost q l r) := by
  let y := true::true::r
  let x := false::false::false::true::false::l
  have first : Go (table o) 15 (returnWord 2 (false::l) (zero (q+2) y))
      (R 4 (false::x) (zero (q+1) y)) := rfl
  have seek := Go.sweepR (show act (table o) 4 false=some (false,true,4) from rfl)
    (q+1) (false::x) y
  have meet : rep false (q+1) (false::x) = zero (q+5) (true::false::l) := by
    change rep false (q+1) (rep false 4 (true::false::l))=_
    rw [rep_add]
  rw [meet] at seek
  have turn : Go (table o) 3 (R 4 (zero (q+5) (true::false::l)) y)
      (L 15 (zero (q+5) (true::false::l)) y) := rfl
  have back := Go.sweepL (show act (table o) 15 false=some (false,false,15) from rfl)
    (q+5) (true::false::l) y
  have last : Go (table o) 2 (L 15 (true::false::l) (zero (q+5) y)) (lost q l r) := rfl
  exact ((((first.plus seek).plus turn).plus back).plus last).time (by omega)

theorem rejectedTwo (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (table o) (bothTime 2 q + mark q + (q+6) + (2*q+26)) (pair 2 q (false::l) r) (lost q l r) :=
  (((right o (p:=2) (by decide) hq (false::l) r).plus (advance o hq bad _ _)).plus
    (terminal o 2 q (false::l) r)).plus (exhaust o q l r)

end TM17.Relay
#print axioms TM17.Relay.leftComposite
#print axioms TM17.Relay.rightComposite
#print axioms TM17.Relay.doublePrime
#print axioms TM17.Relay.reject
#print axioms TM17.Relay.rejectedTwo
