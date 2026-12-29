import QueueColor
/-! Latch17 uses a three-mark success configuration. See NOTICE.
0RA0RK_0LM0RB_1LE0RP_1RC1LJ_0LB1LP_0RF1LM_0LG1LH_0LI0LH_0RL1RA_1LJ0LO_1RN0RD_1RL1RF_1LG1RB_0RN0RB_---1RD_1LB1RQ_0RE0RQ
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Latch
open Split (mark Marker testTime trialCost)

def machine : Machine 17
  | 0 => (some (false,true,0),some (false,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,false,4),some (false,true,15))
  | 3 => (some (true,true,2),some (true,false,9))
  | 4 => (some (false,false,1),some (true,false,15))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,8),some (false,false,7))
  | 8 => (some (false,true,11),some (true,true,0))
  | 9 => (some (true,false,9),some (false,false,14))
  | 10 => (some (true,true,13),some (false,true,3))
  | 11 => (some (true,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (none,some (true,true,3))
  | 15 => (some (true,false,1),some (true,true,16))
  | _ => (some (false,true,4),some (false,true,16))
def code : QueueColor.Code := ⟨false,true,false,false,false,false⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code labels machine := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (zero (n-a+1) (true::l)) (one a (false::r))
def trial (e t : ℕ) (l r : Bits) :=
  R (k:=17) 1 (zero (e+1) (true::zero (t+1) (true::l))) (false::r)
def point (p q : ℕ) (l r : Bits) :=
  R (k:=17) 1 (zero (p-1) (true::false::true::true::l))
    (false::one (q+1) (false::false::r))
def both (p q a : ℕ) (l r : Bits) :=
  gate q a (zero (p+1) (true::true::l)) (false::r)
def accepted (p q : ℕ) (l r : Bits) := both p q 0 l r
def more (r : Bits) := zero 2 r
def Has (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n

variable {n p q : ℕ}

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go machine (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) :=
  QueueColor.test rules hn l r

theorem bounded (e t n : ℕ) (eq : e+t+2=n) (l r : Bits) :
    ∃ a, (a+1 ∣ n ∧ a≤e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) ∧
      Go machine (trialCost e t) (trial e t l r) (gate n a l r) :=
  QueueColor.bounded rules e t n eq l r

theorem left (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go machine (testTime p) (point p q l r)
      (gate p (mark p) (true::l) (one (q+1) (false::false::r))) := by
  have g := (test hp (true::l) (one (q+1) (false::false::r))).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem shift (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go machine (q+4) (gate p 0 (true::l) (one (q+1) (false::false::r)))
      (trial (q-2) 0 (zero (p+1) (true::true::l)) (false::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  let x := true::false::true::zero (p+1) (true::true::l)
  let y := false::false::r
  have u : Go machine 3
      (gate p 0 (true::l) (one (k+2+1) y))
      (R 16 x (one (k+1) y)) := rfl
  have v := Go.sweepR (show act machine 16 true=some (false,true,16) from rfl)
    (k+1) x y
  have w : Go machine 2 (R 16 (zero (k+1) x) y)
      (trial (k+2-2) 0 (zero (p+1) (true::true::l)) (false::r)) := rfl
  exact ((u.plus v).plus w).time (by omega)

def bothTime (p q : ℕ) := testTime p+(q+4)+testTime q

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r) (both p q (mark q) l r) := by
  have g := left hp.two_le q l r
  rw [(test hp.two_le l r).1.zero.mpr hp] at g
  exact (g.plus (shift p hq l r)).plus (test hq _ _).2

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r) (accepted p q l r) := by
  have g := right hp hq.two_le l r
  rw [(test hq.two_le l r).1.zero.mpr hq] at g
  exact g

theorem single : ∀ s b, act machine s b=none ↔ s=14 ∧ b=false := by decide +kernel
end TM17.Latch
#print axioms TM17.Latch.left
#print axioms TM17.Latch.doublePrime
#print axioms TM17.Latch.single
