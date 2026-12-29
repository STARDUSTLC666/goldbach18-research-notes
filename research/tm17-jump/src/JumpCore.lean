import TurnCore
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
/-! R89. Several choices at Q turn the first separator after a right
failure into a second pass of the left-reset program. On the first ten
assignments O0 remains a free transition. Assignment 14 bypasses Q. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
namespace TM17.Jump
open Turn (point gate trial back accepted code labels both probe)
open Split (mark testTime Marker)
abbrev Variant := Fin 15
abbrev Free := Option (Move 17)

def outer (j : Variant) (f : Free) : Free :=
  if j.val<10 then f else
  if j.val<12 then some (true,false,14) else
  if j.val<14 then some (true,false,2) else some (false,true,8)
def qZero : Variant → Fin 17
  | 0 | 1 | 2 | 3 | 9 | 10 | 12 => 3
  | 8 => 16
  | _ => 9
def qOne : Variant → Move 17
  | 0 | 4 => (true,true,2)
  | 1 | 5 => (true,false,2)
  | 2 | 6 | 8 => (true,false,3)
  | 3 | 7 => (true,false,10)
  | 9 => (true,false,16)
  | 10 | 11 => (true,true,14)
  | _ => (false,true,14)

def table (j : Variant) (f : Free) : Machine 17
  | 2 => (some (true,true,4),some (true,true,2))
  | 4 => (some (false,false,9),some (true,false,14))
  | 9 => (some (false,true,8),some (false,false,15))
  | 14 => (outer j f,some (true,false,9))
  | 15 => (some (false,false,if j=14 then 3 else 16),some (true,false,15))
  | 16 => (some (false,true,qZero j),some (qOne j))
  | s => Turn.table s

def width (j : Variant) := if 10≤j.val ∧ j.val<14 then 2 else 1
def launchCost : Variant → ℕ
  | 0 | 1 | 2 | 3 | 9 | 10 | 12 => 9
  | 8 => 11
  | _ => 7
def crossCost (p : ℕ) : Variant → ℕ
  | 0 | 4 | 14 => 6
  | 9 => 2*p+8
  | 10 | 11 => 5
  | 12 | 13 => 7
  | _ => 8

variable (j : Variant) (f : Free) {p q n : ℕ}
theorem rules : QueueColor.Rules code labels (table j f) := by constructor <;> rfl

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go (table j f) (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test (rules j f) hn l r

theorem leftPrime (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go (table j f) (probe p q) (point p q l r) (trial q (back p l) r) := by
  obtain ⟨u,t⟩ := test j f hp.two_le (false::l) (one (q+1) (false::r))
  rw [u.zero.mpr hp] at t
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go (table j f) 7 (gate p 0 (false::l) (one (k+2+1) (false::r)))
      (R 1 x (one (k+1) (false::r))) := rfl
  have scan := Go.sweepR (show act (table j f) 1 true=some (false,true,1) from rfl)
    (k+1) x (false::r)
  exact (t.plus st).plus scan

theorem twoPrimes (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table j f) (both p q) (point p q l (false::false::r)) (accepted p q l r) := by
  obtain ⟨u,t⟩ := test j f hq.two_le (back p l) (false::false::r)
  rw [u.zero.mpr hq] at t
  exact (leftPrime j f hp hq.two_le l _).plus t

theorem toEnd (n a : ℕ) (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go (table j f) a (gate n a l r)
      (R 2 (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  let x := one (n-(b+1)+2) (false::l)
  let y := false::r
  have pre : Go (table j f) 1 (gate n (b+1) l r) (R 2 x (one b y)) := rfl
  have scan := Go.sweepR (show act (table j f) 2 true=some (true,true,2) from rfl)
    b x y
  change Go (table j f) b (R 2 x (one b y))
    (R 2 (one b (one (n-(b+1)+2) (false::l))) y) at scan
  unfold one at scan
  rw [rep_add, show b+(n-(b+1)+2)=n+1 by omega] at scan
  exact (pre.plus scan).time (by omega)

def march (p : ℕ) (l r : Bits) := L (k:=17) 15 (back p l) (false::r)
def home (j : Variant) (p : ℕ) := 2*p+launchCost j

theorem launch (hp : 2≤p) (l r : Bits) :
    Go (table j f) (home j p) (march p l r) (trial p (false::l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := false::false::l
  let y := false::r
  have rev := Go.sweepL (show act (table j f) 15 true=some (true,false,15) from rfl)
    (k+3) x y
  have post : Go (table j f) (launchCost j) (L 15 x (one (k+3) y))
      (R 1 (true::true::x) (one (k+1) y)) := by fin_cases j <;> rfl
  have clear := Go.sweepR (show act (table j f) 1 true=some (false,true,1) from rfl)
    (k+1) (true::true::x) y
  exact ((rev.plus post).plus clear).time (by unfold home;omega)

def edge (p : ℕ) (l r : Bits) := L (k:=17) 15 (false::back p l) (true::r)

theorem longCross (p : ℕ) (l r : Bits) :
    Go (table 9 f) (2*p+8) (edge p l r)
      (L 15 (one p (false::false::l)) (false::true::true::r)) := by
  let y := false::true::r
  let x := false::false::l
  have g : Go (table 9 f) 1 (edge p l r) (L 16 (one (p+1) x) y) := rfl
  have rev := Go.sweepL (show act (table 9 f) 16 true=some (true,false,16) from rfl)
    (p+1) x y
  have m : Go (table 9 f) 2 (L 16 x (one (p+1) y)) (R 2 (true::x) (one p y)) := rfl
  have scan := Go.sweepR (show act (table 9 f) 2 true=some (true,true,2) from rfl)
    p (true::x) y
  rw [rep_push] at scan
  have post : Go (table 9 f) 4 (R 2 (one (p+1) x) y)
      (L 15 (one p x) (false::true::true::r)) := rfl
  exact ((((g.plus rev).plus m).plus scan).plus post).time (by omega)

theorem cross (hp : 2≤p) (l r : Bits) :
    Go (table j f) (crossCost p j) (edge p l r)
      (march (p-width j) l (one (width j) (true::r))) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  fin_cases j <;> first | rfl | exact longCross f (k+2) l r

end TM17.Jump
#print axioms TM17.Jump.launch
#print axioms TM17.Jump.cross
#print axioms TM17.Jump.twoPrimes
