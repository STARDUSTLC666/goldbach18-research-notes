import QueueColor
/-! One-mark controller. Every trial is entered in M, one step
after reading the right delimiter in B. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6500
namespace TM17.Solo
open Split (mark Marker testTime trialCost)

def table : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (true,true,1))
  | 2 => (some (true,false,4),some (true,true,2))
  | 3 => (some (false,true,9),some (true,false,15))
  | 4 => (some (false,true,0),some (false,false,12))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (true,false,7),some (false,false,6))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,14),some (false,false,14))
  | 10 => (some (false,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (false,true,5))
  | 12 => (some (false,true,1),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,1))
  | 14 => (some (false,false,16),some (true,true,16))
  | 15 => (some (false,false,3),some (true,false,15))
  | _ => (some (true,false,2),some (false,true,2))

def code : QueueColor.Code := ⟨true,true,false,false,true,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  L 12 (one (e+1) (false::one (t+1) (false::l))) (false::r)

def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (one (n-a+1) (false::l)) (one a (false::r))

def entry (n : ℕ) (l r : Bits) : Tape 17 :=
  L 12 (one (n-1) (false::true::false::l)) (false::r)

def stack (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def field (q : ℕ) (r : Bits) := one (q+1) (false::r)
def point (p q : ℕ) (l r : Bits) := entry p (false::l) (one q (false::r))
def home (n : ℕ) (l r : Bits) : Tape 17 :=
  L 15 (false::false::l) (field n r)

variable {n a p q : ℕ}

theorem short {e t : ℕ} {l r : Bits} {y : Tape 17}
    (h : Go table (trialCost e t) (QueueColor.trial code labels e t l r) y) :
    Go table (trialCost e t-1) (trial e t l r) y := by
  have pos : 1≤trialCost e t := by
    cases e <;> rw [trialCost,Split.passCost] <;> omega
  have eq (i : ℕ) : iterate table (QueueColor.trial code labels e t l r) (1+i) =
      iterate table (trial e t l r) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (iterate table _ (1+i)).bind _=(iterate table _ i).bind _
      rw [ih]
  unfold Go
  rw [←eq,show 1+(trialCost e t-1)=trialCost e t by omega]
  exact h

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go table (testTime n-1) (entry n l r) (gate n (mark n) l r) := by
  obtain ⟨h,t⟩ := QueueColor.test rules hn l r
  refine ⟨h,?_⟩
  unfold entry
  rw [show n-1=n-2+1 by omega]
  exact short t

theorem prime (hn : n.Prime) (l r : Bits) :
    Go table (testTime n-1) (entry n l r) (gate n 0 l r) := by
  obtain ⟨h,g⟩ := test hn.two_le l r
  rw [h.zero.mpr hn] at g
  exact g

theorem positive (hn : 2≤n) (bad : ¬n.Prime) : 0<mark n ∧ mark n≤n := by
  have h := (test hn [] []).1
  have nz : mark n≠0 := fun e => bad (h.zero.mp e)
  have le := h.proper
  omega

def rewindTime (n a : ℕ) := n-a+2
theorem rewind (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go table (rewindTime n a) (gate n a l r)
      (L 15 (false::l) (field n r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let m := n-(i+1)+1
  let y := one (i+1) (false::r)
  have u : Go table 1 (gate n (i+1) l r)
      (L 15 (one m (false::l)) y) := rfl
  have v := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    m (false::l) y
  unfold y one at v
  rw [rep_add,show m+(i+1)=n+1 by unfold m;omega] at v
  exact (u.plus v).time (by unfold rewindTime m;omega)

theorem cross (p : ℕ) (l r : Bits) :
    Go table (p+2) (L 15 (false::stack p l) r) (home p l r) := by
  let y := false::r
  let x := false::false::l
  have u : Go table 2 (L 15 (false::stack p l) r)
      (L 15 (one p x) (true::y)) := rfl
  have v := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    p x (true::y)
  rw [rep_push] at v
  exact (u.plus v).time (by omega)

theorem launch (hn : 2≤n) (l r : Bits) :
    Go table (n+6) (home n l r) (entry (n-1) (false::l) (true::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,n=i+2 := ⟨n-2,by omega⟩
  let x := false::true::false::false::l
  let y := false::r
  have u : Go table 5 (home (i+2) l r) (R 2 x (one (i+1) y)) := rfl
  have v := Go.sweepR (show act table 2 true=some (true,true,2) from rfl)
    (i+1) x y
  have t : Go table 2 (R 2 (one (i+1) x) y)
      (entry (i+2-1) (false::l) (true::r)) := rfl
  exact ((u.plus v).plus t).time (by omega)

theorem rightLaunch (hp : 1≤p) (hq : 2≤q) (l r : Bits) :
    Go table (q+8) (gate p 0 (false::l) (one q (false::r))) (entry q (stack (p-1) l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+2 := ⟨q-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,p=j+1 := ⟨p-1,by omega⟩
  let x := true::false::true::false::stack j l
  let y := false::r
  have u : Go table 9 (gate (j+1) 0 (false::l) (one (i+2) (false::r))) (R 1 x (one i y)) := rfl
  have v := Go.sweepR (show act table 1 true=some (true,true,1) from rfl) i x y
  unfold x at v
  rw [rep_push] at v
  have t : Go table 1 (R 1 (one (i+1) (false::true::false::stack j l)) y)
      (entry (i+2) (stack (j+1-1) l) r) := rfl
  exact ((u.plus v).plus t).time (by omega)

theorem loopOne (l r : Bits) : Go table 2 (entry 1 l r) (entry 1 l r) := rfl
theorem total : ∀ s b, (act table s b).isSome=true := by decide +kernel
end TM17.Solo
#print axioms TM17.Solo.rules
#print axioms TM17.Solo.launch
#print axioms TM17.Solo.rightLaunch
#print axioms TM17.Solo.rewind
#print axioms TM17.Solo.cross
#print axioms TM17.Solo.loopOne
#print axioms TM17.Solo.total
