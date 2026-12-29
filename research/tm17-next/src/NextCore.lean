import ColorCore
/-! Next17, adapted from R84 OrbitCore and R82 ColorCore.
The controller is new. The trial code has the same six colors as Orbit17.
See NOTICE for upstream contributions and the Apache-2.0 license.
1RA1RK_0LM1RB_1LE1RC_0RO1LP_0RI0LM_1RF1LM_1LH0LG_0LH0LI_0RA1RL_0RJ1RQ_0RN1RD_0RL0RF_0RB1LG_1RN1RB_1LO1LE_0LJ1LP_0LP0RC
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Next
open Split (mark Marker testTime trialCost)
def machine : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (true,true,1))
  | 2 => (some (true,false,4),some (true,true,2))
  | 3 => (some (false,true,14),some (true,false,15))
  | 4 => (some (false,true,8),some (false,false,12))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (true,false,7),some (false,false,6))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,9),some (true,true,16))
  | 10 => (some (false,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (false,true,5))
  | 12 => (some (false,true,1),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,1))
  | 14 => (some (true,false,14),some (true,false,4))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (false,false,15),some (false,true,2))
def code : ColorCore.Code := ⟨true,true,false,false,true,true⟩
def labels : ColorCore.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,13⟩
theorem rules : ColorCore.Rules code labels machine := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (one (n-a+1) (false::l)) (one a (false::r))

def trial (e t : ℕ) (l r : Bits) :=
  R (k:=17) 1 (one (e+1) (false::one (t+1) (false::l))) (false::r)

variable {n p q : ℕ}

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go machine (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) :=
  ColorCore.test rules hn l r

theorem bounded (e t n : ℕ) (eq : e+t+2=n) (l r : Bits) :
    ∃ a, (a+1 ∣ n ∧ a≤e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) ∧
      Go machine (trialCost e t) (trial e t l r) (gate n a l r) :=
  ColorCore.bounded rules e t n eq l r

def pair (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (one (p-1) (false::true::false::l)) (false::one (q+1) (false::false::r))

theorem left (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go machine (testTime p) (pair p q l r)
      (gate p (mark p) l (one (q+1) (false::false::r))) := by
  have g := (test hp l (one (q+1) (false::false::r))).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go machine (q+6) (gate p 0 l (one (q+1) (false::false::r)))
      (trial (q-2) 0 (one (p+1) (false::l)) (false::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::true::false::one (p+1) (false::l)
  have start : Go machine 8 (gate p 0 l (one (e+2+1) (false::false::r)))
      (R 1 (true::x) (one e (false::false::r))) := rfl
  have sweep := Go.sweepR (show act machine 1 true=some (true,true,1) from rfl)
    e (true::x) (false::false::r)
  rw [rep_push] at sweep
  exact (start.plus sweep).time (by omega)

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go machine (testTime p+(q+6)+testTime q) (pair p q l r)
      (gate q (mark q) (one (p+1) (false::l)) (false::r)) := by
  have g := left hp.two_le q l r
  rw [(test hp.two_le l r).1.zero.mpr hp] at g
  exact (g.plus (rightEntry p hq l r)).plus (test hq _ _).2

def post (z : Tape 17) := L (k:=17) 12 z.left (false::z.right)
def point (p q : ℕ) (l r : Bits) := post (pair p q (false::l) r)
def entry (n : ℕ) (r : Bits) := point (n-3) 3 [] r
def more (r : Bits) := zero 2 r
def Has (n : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

theorem total : ∀ s b, act machine s b ≠ none := by decide +kernel

end TM17.Next
#print axioms TM17.Next.left
#print axioms TM17.Next.right
#print axioms TM17.Next.total
