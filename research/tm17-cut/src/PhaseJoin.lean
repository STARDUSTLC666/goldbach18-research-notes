import PhaseCore
/-! Reuse the old split as a counter input, one wrap before an
ordinary truncated trial. Together with the two new right-hand
ones this computes the necessary composite exit for the next row. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Phase
open Split (trialCost)

def tail (r : Bits) := one 3 (false::r)
def bridge (p q : ℕ) (l r : Bits) :=
  QueueColor.counter code labels (q-2) 0 0 (p+1) (false::l) (tail r)
def common (p q : ℕ) (l r : Bits) :=
  QueueColor.counter code labels 0 (q-2) 1 p (false::l) (tail r)
def short (p q : ℕ) (l r : Bits) :=
  QueueColor.trial code labels (q-2) p (false::l) (tail r)
def out (n a : ℕ) (l r : Bits) := gate n a (false::l) (tail r)
def delay (q : ℕ) := 2*q+8
def reload (p q : ℕ) := delay q + trialCost (q-2) p

variable (f : Free) {p q n a : ℕ}

theorem load (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (table f) (q+5) (accepted p q l r) (bridge p q l r) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::back p l
  let y := false::tail r
  have g : Go (table f) 5 (accepted p (e+2) l r) (L 16 (one (e+1) x) y) := rfl
  have scan := Go.sweepL (show act (table f) 16 true=some (true,false,16) from rfl)
    (e+1) x y
  have join : Go (table f) 1 (L 16 x (one (e+1) y)) (bridge p (e+2) l r) := rfl
  exact ((g.plus scan).plus join).time (by omega)

theorem sync (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (table f) (delay q+(q+2)) (accepted p q l r) (common p q l r) ∧
    Go (table f) (q+2) (short p q l r) (common p q l r) := by
  have g := QueueColor.wrap (rules f) (q-2) 0 p (false::l) (tail r)
  exact ⟨((load f p hq l r).plus g).time (by unfold delay;omega),
    (QueueColor.beginTrial (rules f) (q-2) p (false::l) (tail r)).time (by omega)⟩

theorem dropPrefix {x y z : Tape 17} {d t : ℕ}
    (h : Go (table f) d x y) (g : Go (table f) t x z) (le : d≤t) :
    Go (table f) (t-d) y z := by
  have e (i : ℕ) : iterate (table f) x (d+i)=iterate (table f) y i := by
    induction i with
    | zero => exact h
    | succ i ih =>
      change (iterate (table f) x (d+i)).bind _=(iterate (table f) y i).bind _
      rw [ih]
  unfold Go
  rw [←e,show d+(t-d)=t by omega]
  exact g

def MaxDiv (n d a : ℕ) :=
  a+1∣n ∧ a≤d ∧ ∀ j, a+1<j → j≤d+1 → ¬j∣n

theorem unique {d b : ℕ} (u : MaxDiv n d a) (v : MaxDiv n d b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (u.2.2 (b+1) (by omega) (by have := v.2.1;omega) v.1).elim
  · exact h
  exact (v.2.2 (a+1) (by omega) (by have := u.2.1;omega) u.1).elim

theorem restart (p : ℕ) (hq : 2≤q) :
    ∃ a, MaxDiv (p+q) (q-2) a ∧
      ∀ l r, Go (table f) (reload p q) (accepted p q l r) (out (p+q) a l r) := by
  have trial (l r : Bits) := QueueColor.bounded (rules f)
    (q-2) p (p+q) (by omega) (false::l) (tail r)
  obtain ⟨a,e,_⟩ := trial [] []
  refine ⟨a,e,?_⟩
  intro l r
  obtain ⟨b,u,g⟩ := trial l r
  obtain rfl := unique (n:=p+q) (d:=q-2) e u
  have bound : q+2≤trialCost (q-2) p := by
    obtain ⟨k,eq⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
    rw [eq,show k+2-2=k by omega]
    cases k <;> rw [trialCost] <;> unfold Split.passCost <;> omega
  obtain ⟨i,j⟩ := sync f p hq l r
  have w := i.plus (dropPrefix f j g bound)
  exact w.time (by unfold reload;omega)

theorem evenExit (p : ℕ) (hq : 3≤q) (he : 2∣p+q) :
    ∃ a, 0<a ∧ MaxDiv (p+q) (q-2) a ∧
      ∀ l r, Go (table f) (reload p q) (accepted p q l r) (out (p+q) a l r) := by
  obtain ⟨a,h,d⟩ := restart f p (show 2≤q by omega)
  refine ⟨a,?_,h,d⟩
  by_contra! zero
  exact h.2.2 2 (by omega) (by omega) he

theorem restore (hp : p.Prime) (hq : q.Prime) (big : 3≤q) (he : 2∣p+q) :
    ∃ a, 0<a ∧ MaxDiv (p+q) (q-2) a ∧
      ∀ l r, Go (table f) (both p q+reload p q)
        (point p q l (false::false::r)) (out (p+q) a l r) := by
  obtain ⟨a,h,e,g⟩ := evenExit f p big he
  exact ⟨a,h,e,fun l r => (twoPrimes f hp hq l r).plus (g l r)⟩

end TM17.Phase
#print axioms TM17.Phase.sync
#print axioms TM17.Phase.restart
#print axioms TM17.Phase.restore
