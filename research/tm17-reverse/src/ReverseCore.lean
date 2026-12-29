import QueueColor
/-! A 17-state countdown from p to p-1. At p=1 the dispatch
takes a different path and reaches C0. See NOTICE for attribution. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Reverse
open Split (mark Marker testTime)

/- 1RA1RK_0LM0RB_---1LO_0RI1RE_0RJ1RE_0RF1LM_0LG1LH_0LH0LI_0RA1RL_0LQ1LO_1RN1RD_0RL1RF_1LG1RB_0RN0RB_1LQ1LO_0RI1LP_0LC0LP -/
def table0 : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (none,some (true,false,14))
  | 3 => (some (false,true,8),some (true,true,4))
  | 4 => (some (false,true,9),some (true,true,4))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,false,16),some (true,false,14))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,16),some (true,false,14))
  | 15 => (some (false,true,8),some (true,false,15))
  | _ => (some (false,false,2),some (false,false,15))

/- 1RA1RK_0LM1RB_---1LO_0RI1RE_0RJ1RE_1RF1LM_1LH0LG_0LH0LI_0RA1RL_0LQ1LO_0RN1RD_0RL0RF_0RB1LG_1RN1RB_1LQ1LO_0RI1LP_0LC0LP -/
def table1 : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (true,true,1))
  | 2 => (none,some (true,false,14))
  | 3 => (some (false,true,8),some (true,true,4))
  | 4 => (some (false,true,9),some (true,true,4))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (true,false,7),some (false,false,6))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,false,16),some (true,false,14))
  | 10 => (some (false,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (false,true,5))
  | 12 => (some (false,true,1),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,1))
  | 14 => (some (true,false,16),some (true,false,14))
  | 15 => (some (false,true,8),some (true,false,15))
  | _ => (some (false,false,2),some (false,false,15))

def table (g : Bool) := if g then table1 else table0
def code (g : Bool) : QueueColor.Code := ⟨true,true,false,false,g,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩

variable (g : Bool)
theorem rules : QueueColor.Rules (code g) labels (table g) := by
  cases g <;> constructor <;> rfl

def point (p q : ℕ) (l r : Bits) :=
  R (k:=17) 15 (false::false::l)
    (false::one (p+1) (false::one (q+1) (false::false::r)))

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (one (n-a+1) (false::l)) (one a (false::r))

def join (p q : ℕ) (l r : Bits) :=
  R (k:=17) 4 (one (p+1) (false::false::false::l))
    (false::one (q+1) (false::false::r))

def right (p q a : ℕ) (l r : Bits) :=
  gate q a (one (p+1) (false::false::false::l)) (false::r)

def testCost (n : ℕ) := n+4+testTime n

variable {n p q a : ℕ}

theorem marker (hn : 2≤n) : Marker n (mark n) :=
  (QueueColor.test (rules false) hn [] []).1

theorem dispatch (s : Fin 17) (h : s=15 ∨ s=3) (hn : 2≤n) (l r : Bits) :
    Go (table g) (testCost n) (R s l (false::one (n+1) (false::r)))
      (gate n (mark n) l r) := by
  let t := one (n-2) (false::r)
  have u : Go (table g) 6 (R s l (false::true::true::true::t))
      (R 1 (g::(!g)::true::false::l) t) := by
    rcases h with rfl|rfl <;> cases g <;> rfl
  have b' := Go.sweepR (rules g).br (n-2) (g::(!g)::true::false::l) (false::r)
  change Go (table g) (n-2) (R 1 (g::(!g)::true::false::l) t)
    (R 1 (rep g (n-2) (g::(!g)::true::false::l)) (false::r)) at b'
  rw [rep_push] at b'
  have v := (QueueColor.test (rules g) hn l r).2
  rw [show n+1=n-2+3 by omega]
  exact ((u.plus b').plus v).time (by unfold testCost;omega)

theorem leftTest (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (table g) (testCost p) (point p q l r)
      (gate p (mark p) (false::false::l) (one (q+1) (false::false::r))) :=
  dispatch g 15 (.inl rfl) hp _ _

theorem secondTest (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go (table g) (testCost p+testCost q) (point p q l r)
      (right p q (mark q) l r) := by
  have a := leftTest g hp.two_le q l r
  rw [(marker hp.two_le).zero.mpr hp] at a
  exact a.plus (dispatch g 3 (.inr rfl) hq _ _)

theorem accepted (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table g) (testCost p+testCost q) (point p q l r)
      (right p q 0 l r) := by
  have a := secondTest g hp hq.two_le l r
  rwa [(marker hq.two_le).zero.mpr hq] at a

end TM17.Reverse
#print axioms TM17.Reverse.dispatch
#print axioms TM17.Reverse.accepted
