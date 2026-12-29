import QueueColor
/-! 15 states, a binary tape and one undefined action.
Unrolled candidates require no primality information. The left and right
trial controls share state M. See NOTICE for upstream attribution.
1RA1RK_0LM0RB_0RD0RC_0RC0RJ_0RO1RB_0RF1LM_0LG1LH_0LH0LI_0RA1RL_1RE0RJ_1RN0RD_0RL1RF_1LG1RB_0RN0RB_0RK---
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000
namespace TM17.Packet

def table : Machine 15
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (false,true,3),some (false,true,2))
  | 3 => (some (false,true,2),some (false,true,9))
  | 4 => (some (false,true,14),some (true,true,1))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (true,true,4),some (false,true,9))
  | 10 => (some (true,true,13),some (false,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | _ => (some (false,true,10),none)

def code : QueueColor.Code := ⟨true,true,false,false,false,false⟩
def ids : QueueColor.Labels 15 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code ids table := by constructor <;> rfl

abbrev Part := Bits → Bits
def raw (n : ℕ) (r : Bits) := one (n-1) (false::r)
def active (l : Bits) := true::true::false::l
def pre (s : Fin 15) (l r : Bits) :=
  R s (if s=1 then active l else l) r

def Reads (i : Fin 15) (f : Part) (j : Fin 15) (d : ℕ) :=
  ∀ l, ∃ t v, d≤t ∧ ∀ r, Go table t (pre i l (f r)) (pre j v r)

variable {i j k : Fin 15} {d e a n : ℕ} {f g : Part}

theorem Reads.thenDo (h : Reads i f j d) (u : Reads j g k e) (b : a≤d+e) :
    Reads i (fun r => f (g r)) k a := by
  intro l
  obtain ⟨t,v,b1,x⟩ := h l
  obtain ⟨t',v',b2,y⟩ := u v
  exact ⟨t+t',v',by omega,fun r => (x _).plus (y r)⟩

def mid (r : Bits) := false::false::true::false::false::false::true::false::true::r
theorem midC : Reads 2 mid 1 0 := by
  intro l
  exact ⟨9, false::false::false::false::false::false::l, by decide, fun _ => rfl⟩
theorem midD : Reads 3 mid 2 0 := by
  intro l
  exact ⟨9, false::false::false::false::false::true::false::false::false::l, by decide, fun _ => rfl⟩
theorem midE : Reads 4 mid 9 0 := by
  intro l
  exact ⟨9, false::false::false::false::false::false::false::false::false::l, by decide, fun _ => rfl⟩
def between (r : Bits) := false::false::true::false::false::false::true::true::false::false::false::true::false::true::r
theorem betweenC : Reads 2 between 2 0 := by
  intro l
  exact ⟨14, false::false::false::false::false::true::false::false::false::false::false::false::false::false::l, by decide, fun _ => rfl⟩
theorem betweenD : Reads 3 between 2 0 := by
  intro l
  exact ⟨14, false::false::false::false::false::true::false::false::false::false::true::false::false::false::l, by decide, fun _ => rfl⟩
theorem betweenE : Reads 4 between 1 0 := by
  intro l
  exact ⟨14, false::false::false::false::false::false::false::false::false::false::false::l, by decide, fun _ => rfl⟩
def openRow (r : Bits) := false::true::false::false::false::true::true::false::true::r
theorem openRowC : Reads 2 openRow 1 0 := by
  intro l
  exact ⟨9, false::false::false::true::false::false::l, by decide, fun _ => rfl⟩
theorem openRowD : Reads 3 openRow 1 0 := by
  intro l
  exact ⟨9, false::false::false::false::false::false::l, by decide, fun _ => rfl⟩

theorem skipC (hn : 2≤n) : Reads 2 (raw n) 3 n := by
  intro l
  refine ⟨n-1+1,false::zero (n-1) l,by omega,?_⟩
  intro r
  have u := Go.sweepR (show act table 2 true=some (false,true,2) from rfl)
    (n-1) l (false::r)
  have v := Go.stepR (show act table 2 false=some (false,true,3) from rfl)
    (zero (n-1) l) r
  exact u.plus v

theorem skipJ (hn : 2≤n) : Reads 9 (raw n) 4 n := by
  intro l
  refine ⟨n-1+1,true::zero (n-1) l,by omega,?_⟩
  intro r
  have u := Go.sweepR (show act table 9 true=some (false,true,9) from rfl)
    (n-1) l (false::r)
  have v := Go.stepR (show act table 9 false=some (true,true,4) from rfl)
    (zero (n-1) l) r
  exact u.plus v

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=15) 3 (false::one (n-a) (false::l)) (one a (false::r))

theorem probe (hn : 2≤n) (l r : Bits) :
    Go table (n-1+Split.testTime n) (pre 1 l (raw n r))
      (gate n (Split.mark n) l r) := by
  have u := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (n-1) (active l) (false::r)
  have v := (QueueColor.test rules hn l r).2
  unfold QueueColor.trial at v
  rw [show n-2+1=n-1 by omega] at v
  exact u.plus v

theorem yes (hn : n.Prime) : Reads 1 (raw n) 2 n := by
  intro l
  refine ⟨n-1+Split.testTime n+1,false::false::one n (false::l),by omega,?_⟩
  intro r
  have u := probe hn.two_le l r
  rw [((QueueColor.test rules hn.two_le l r).1.zero.mpr hn)] at u
  have v := Go.stepR (show act table 3 false=some (false,true,2) from rfl)
    (false::one (n-0) (false::l)) r
  exact u.plus v

theorem no (hn : 2≤n) (bad : ¬n.Prime) : Reads 1 (raw n) 4 n := by
  intro l
  have h : Split.mark n≠0 := fun e => bad ((QueueColor.test rules hn l []).1.zero.mp e)
  obtain ⟨k,eq⟩ : ∃ k,Split.mark n=k+1 := ⟨Split.mark n-1,by omega⟩
  let x := false::one (n-(k+1)) (false::l)
  refine ⟨n-1+Split.testTime n+1+k+1,true::zero k (false::x),by omega,?_⟩
  intro r
  have u := probe hn l r
  rw [eq] at u
  have v := Go.stepR (show act table 3 true=some (false,true,9) from rfl)
    x (one k (false::r))
  have t := Go.sweepR (show act table 9 true=some (false,true,9) from rfl)
    k (false::x) (false::r)
  have w := Go.stepR (show act table 9 false=some (true,true,4) from rfl)
    (zero k (false::x)) r
  exact ((u.plus v).plus t).plus w

end TM17.Packet
#print axioms TM17.Packet.probe
#print axioms TM17.Packet.yes
#print axioms TM17.Packet.no
