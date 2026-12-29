import QueueColor
/-! A restart arm for the zero-coded Queue trial. Seventeen labels
suffice for both prime branches and genuine exhaustion at E1.
The five controller slots C0, C1, D1, P0 and P1 are parameters.
No return on a composite is assumed or proved in this module.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Phase
open Split (mark Marker testTime)

structure Free where
  C : Row 17
  D1 : Option (Move 17)
  P : Row 17

def table (f : Free) : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => f.C
  | 3 => (some (false,true,14),f.D1)
  | 4 => (some (true,false,6),none)
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,8),some (false,false,16))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,14),some (true,false,9))
  | 15 => f.P
  | _ => (some (true,false,8),some (true,false,16))

def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,4,13⟩
theorem rules (f : Free) : QueueColor.Rules code labels (table f) := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (one (n-a+1) (false::l)) (one a (false::r))
def trial (n : ℕ) (l r : Bits) :=
  R (k:=17) 1 (zero (n-1) (true::true::false::l)) (false::r)
def point (p q : ℕ) (l r : Bits) := trial p (false::l) (one (q+1) (false::r))
def back (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def accepted (p q : ℕ) (l r : Bits) := gate q 0 (back p l) (false::false::r)
def probe (p q : ℕ) := testTime p + 7 + (q-1)
def both (p q : ℕ) := probe p q + testTime q

variable (f : Free) {p q n : ℕ}

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go (table f) (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test (rules f) hn l r

theorem leftPrime (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go (table f) (probe p q) (point p q l r) (trial q (back p l) r) := by
  have t := (test f hp.two_le (false::l) (one (q+1) (false::r))).2
  rw [(test f hp.two_le l r).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go (table f) 7 (gate p 0 (false::l) (one (e+2+1) (false::r)))
      (R 1 x (one (e+1) (false::r))) := rfl
  have scan := Go.sweepR (show act (table f) 1 true=some (false,true,1) from rfl)
    (e+1) x (false::r)
  exact (t.plus st).plus scan

theorem twoPrimes (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table f) (both p q) (point p q l (false::false::r)) (accepted p q l r) := by
  have t := (test f hq.two_le (back p l) (false::false::r)).2
  rw [(test f hq.two_le l r).1.zero.mpr hq] at t
  exact (leftPrime f hp hq.two_le l _).plus t

theorem exhausted (q : ℕ) (l r : Bits) :
    ∃ x, Go (table f) 1 (point 1 q l r) x ∧ step (table f) (view x)=none ∧
      x.s=4 ∧ x.here=true ∧ x.right=false::one (q+1) (false::r) :=
  ⟨L 4 (true::true::false::false::l) (false::one (q+1) (false::r)),rfl,rfl,rfl,rfl,rfl⟩

end TM17.Phase
#print axioms TM17.Phase.leftPrime
#print axioms TM17.Phase.twoPrimes
#print axioms TM17.Phase.exhausted
