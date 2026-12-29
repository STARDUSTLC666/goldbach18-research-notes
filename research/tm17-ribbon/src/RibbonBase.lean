import QueueColor
/-! A fourteen-state binary controller with one undefined action.
State N doubles as the entry point for primality probes.
D is both the gate and a skip instruction. See NOTICE for attribution.
1RA1RK_0LM0RB_---0RA_1RC1RE_1RJ1RE_0RF1LM_0LG1LH_0LH0LI_0RA1RL_1RD1RJ_1RN1RD_0RL1RF_1LG1RB_0RN0RB
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Ribbon

def table : Machine 14
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (none,some (false,true,0))
  | 3 => (some (true,true,2),some (true,true,4))
  | 4 => (some (true,true,9),some (true,true,4))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (true,true,3),some (true,true,9))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | _ => (some (false,true,13),some (false,true,1))

def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def ids : QueueColor.Labels 14 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code ids table := by constructor <;> rfl

abbrev Part := Bits → Bits
def raw (n : ℕ) (r : Bits) := one (n-1) (false::r)
def active (l : Bits) := true::true::false::l
def pre (s : Fin 14) (l r : Bits) :=
  R s (if s=13 then active l else l) r

def Reads (i : Fin 14) (f : Part) (j : Fin 14) (d : ℕ) :=
  ∀ l, ∃ t v, d≤t ∧ ∀ r, Go table t (pre i l (f r)) (pre j v r)

variable {i j k : Fin 14} {d e a n : ℕ} {f g : Part}

theorem Reads.thenDo (h : Reads i f j d) (u : Reads j g k e) (b : a≤d+e) :
    Reads i (fun r => f (g r)) k a := by
  intro l
  obtain ⟨t,v,b1,x⟩ := h l
  obtain ⟨t',v',b2,y⟩ := u v
  exact ⟨t+t',v',by omega,fun r => (x _).plus (y r)⟩

def mid (r : Bits) := true::true::false::r
theorem midC : Reads 2 mid 13 0 := by
  intro l
  exact ⟨3, l, by decide, fun _ => rfl⟩
theorem midD : Reads 3 mid 9 0 := by
  intro l
  exact ⟨3, true::true::true::l, by decide, fun _ => rfl⟩
theorem midJ : Reads 9 mid 3 0 := by
  intro l
  exact ⟨3, true::true::true::l, by decide, fun _ => rfl⟩
def between (r : Bits) := true::true::true::true::false::false::true::true::false::r
theorem betweenC : Reads 2 between 9 0 := by
  intro l
  exact ⟨9, true::true::true::true::true::true::true::true::false::l, by decide, fun _ => rfl⟩
theorem betweenD : Reads 3 between 9 0 := by
  intro l
  exact ⟨9, true::true::true::true::true::true::true::true::true::l, by decide, fun _ => rfl⟩
theorem betweenJ : Reads 9 between 13 0 := by
  intro l
  exact ⟨9, true::true::true::true::true::true::l, by decide, fun _ => rfl⟩
def openRow (r : Bits) := true::true::true::true::false::false::false::true::true::false::r
theorem openRowC : Reads 2 openRow 13 0 := by
  intro l
  exact ⟨10, true::true::true::true::true::true::false::l, by decide, fun _ => rfl⟩
theorem openRowD : Reads 3 openRow 13 0 := by
  intro l
  exact ⟨10, true::true::true::true::true::true::true::l, by decide, fun _ => rfl⟩

theorem skipJ (hn : 2≤n) : Reads 9 (raw n) 3 n := by
  intro l
  refine ⟨n-1+1,true::one (n-1) l,by omega,?_⟩
  intro r
  have u := Go.sweepR (show act table 9 true=some (true,true,9) from rfl)
    (n-1) l (false::r)
  have v := Go.stepR (show act table 9 false=some (true,true,3) from rfl)
    (one (n-1) l) r
  exact u.plus v

theorem reject (k : ℕ) (l r : Bits) :
    Go table (1+k+1) (R 3 l (one (k+1) (false::r))) (R 9 (true::one k (true::l)) r) := by
  have v := Go.stepR (show act table 3 true=some (true,true,4) from rfl)
    l (one k (false::r))
  have t := Go.sweepR (show act table 4 true=some (true,true,4) from rfl)
    k (true::l) (false::r)
  have w := Go.stepR (show act table 4 false=some (true,true,9) from rfl)
    (one k (true::l)) r
  exact (v.plus t).plus w

theorem skipD (hn : 2≤n) : Reads 3 (raw n) 9 n := by
  intro l
  refine ⟨1+(n-2)+1,true::one (n-2) (true::l),by omega,?_⟩
  intro r
  unfold raw
  rw [show n-1=n-2+1 by omega]
  exact reject (n-2) l r

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=14) 3 (true::one (n-a) (false::l)) (one a (false::r))

theorem probe (hn : 2≤n) (l r : Bits) :
    Go table (n-1+Split.testTime n) (pre 13 l (raw n r))
      (gate n (Split.mark n) l r) := by
  have a := Go.stepR (show act table 13 true=some (false,true,1) from rfl)
    (active l) (one (n-2) (false::r))
  have b := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (n-2) (false::active l) (false::r)
  rw [rep_push] at b
  have v := (QueueColor.test rules hn l r).2
  have g := (a.plus b).plus v
  unfold raw
  rw [show n-1=n-2+1 by omega]
  exact g.time (by omega)

theorem yes (hn : n.Prime) : Reads 13 (raw n) 2 n := by
  intro l
  refine ⟨n-1+Split.testTime n+1,true::true::one n (false::l),by omega,?_⟩
  intro r
  have u := probe hn.two_le l r
  rw [((QueueColor.test rules hn.two_le l r).1.zero.mpr hn)] at u
  have v := Go.stepR (show act table 3 false=some (true,true,2) from rfl)
    (true::one (n-0) (false::l)) r
  exact u.plus v

theorem no (hn : 2≤n) (bad : ¬n.Prime) : Reads 13 (raw n) 9 n := by
  intro l
  have h : Split.mark n≠0 := fun e => bad ((QueueColor.test rules hn l []).1.zero.mp e)
  obtain ⟨k,eq⟩ : ∃ k,Split.mark n=k+1 := ⟨Split.mark n-1,by omega⟩
  let x := true::one (n-(k+1)) (false::l)
  refine ⟨n-1+Split.testTime n+(1+k+1),true::one k (true::x),by omega,?_⟩
  intro r
  have u := probe hn l r
  rw [eq] at u
  exact u.plus (reject k x r)

end TM17.Ribbon
#print axioms TM17.Ribbon.probe
#print axioms TM17.Ribbon.yes
#print axioms TM17.Ribbon.no
