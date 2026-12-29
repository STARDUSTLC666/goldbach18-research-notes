import TwigColor
/-! Twig16. E is the old Q. The old E is removed. M1 enters N.
The single missing action is C0. See NOTICE.
0RA0RK_0LM0RB_---0RP_1RC1LO_1LB0RE_0RF1LM_0LG1LH_0LI0LH_0RL1RA_1LJ1LE_1RN0RD_1RL1RF_1LG1RN_0RN0RB_1LO1RC_1LJ1RE
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Twig
open Split (mark Marker testTime trialCost)

def machine : Machine 16
  | 0 => (some (false,true,0),some (false,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (none,some (false,true,15))
  | 3 => (some (true,true,2),some (true,false,14))
  | 4 => (some (true,false,1),some (false,true,4))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,8),some (false,false,7))
  | 8 => (some (false,true,11),some (true,true,0))
  | 9 => (some (true,false,9),some (true,false,4))
  | 10 => (some (true,true,13),some (false,true,3))
  | 11 => (some (true,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,13))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,14),some (true,true,2))
  | _ => (some (true,false,9),some (true,true,4))
def code : TwigColor.Code := ⟨false,true,false,false,false,false⟩
def labels : TwigColor.Labels 16 := ⟨0,1,3,5,6,7,8,10,11,12,12,13,13⟩
theorem rules : TwigColor.Rules code labels machine := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=16) 3 (zero (n-a+1) (true::l)) (one a (false::r))
def trial (e t : ℕ) (l r : Bits) :=
  R (k:=16) 1 (zero (e+1) (true::zero (t+1) (true::l))) (false::r)

def frame (n : ℕ) (l : Bits) := zero n (true::false::l)
def front (n : ℕ) (l r : Bits) :=
  R (k:=16) 2 (true::false::l) (one (n+2) (false::r))
def entry (n : ℕ) (l r : Bits) :=
  R (k:=16) 1 (zero (n-1) (true::false::true::false::l)) (false::r)
def point (p q : ℕ) (l r : Bits) :=
  entry p l (one (q+2) (false::false::r))
def accepted (p q : ℕ) (l r : Bits) :=
  gate q 0 (false::frame p l) (true::false::r)
def more (r : Bits) := zero 2 r

variable {n p q : ℕ}

theorem single : ∀ s b, act machine s b=none ↔ s=2 ∧ b=false := by decide +kernel

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go machine (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) :=
  TwigColor.test rules hn l r

theorem bounded (e t n : ℕ) (eq : e+t+2=n) (l r : Bits) :
    ∃ a, (a+1 ∣ n ∧ a≤e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) ∧
      Go machine (trialCost e t) (trial e t l r) (gate n a l r) :=
  TwigColor.bounded rules e t n eq l r


theorem start (hn : 1≤n) (l r : Bits) :
    Go machine (n+3) (front n l r) (entry n l (true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  let x := true::false::true::false::l
  let y := false::r
  have u : Go machine 2 (front (k+1) l r)
      (R 4 x (one (k+1) y)) := rfl
  have v := Go.sweepR (show act machine 4 true=some (false,true,4) from rfl)
    (k+1) x y
  have w : Go machine 1 (R 4 (zero (k+1) x) y)
      (entry (k+1) l (true::r)) := rfl
  exact ((u.plus v).plus w).time (by omega)

theorem checkEntry (hn : 2≤n) (l r : Bits) :
    Go machine (testTime n) (entry n l r) (gate n (mark n) (false::l) r) := by
  have g := (test hn (false::l) r).2
  unfold trial at g
  rw [show n-2+1=n-1 by omega] at g
  exact g


def finish (l r : Bits) :=
  R (k:=16) 2 (true::zero 4 (true::false::l)) (false::r)

theorem turn (l r : Bits) :
    Go machine 4 (entry 1 l (true::false::r)) (entry 3 l r) := rfl

theorem stopped (l r : Bits) : step machine (view (finish l r))=none := rfl

theorem short (l r : Bits) :
    Go machine 39 (front 1 l (false::false::r)) (finish l r) := by
  have a := (start (by decide : 1≤1) l (false::false::r)).plus (turn l (false::r))
  have b := checkEntry (by decide : 2≤3) l (false::r)
  rw [(test (by decide : 2≤3) [] []).1.zero.mpr Nat.prime_three] at b
  have c : Go machine 1 (gate 3 0 (false::l) (false::r)) (finish l r) := rfl
  exact (a.plus b).plus c

end TM17.Twig
#print axioms TM17.Twig.single
#print axioms TM17.Twig.start
#print axioms TM17.Twig.checkEntry
#print axioms TM17.Twig.turn
#print axioms TM17.Twig.short
#print axioms TM17.Twig.stopped
