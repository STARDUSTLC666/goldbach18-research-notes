import QueueColor
/-! A one-cell shift of the second trial.
The new controller uses D0 C0 J0 P1 on entry to the right field
and a distinct seven-step program when the field has ended. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6500
namespace TM17.Shift
open Split (mark Marker testTime trialCost)

def table : Machine 17
  | 0 => (some (false,true,0),some (false,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,true,9),some (false,true,16))
  | 3 => (some (false,false,2),some (true,false,14))
  | 4 => (some (true,false,14),some (true,true,2))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,8),some (false,false,7))
  | 8 => (some (false,true,11),some (true,true,0))
  | 9 => (some (false,true,15),some (false,true,4))
  | 10 => (some (true,true,13),some (false,true,3))
  | 11 => (some (true,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,14),some (false,false,4))
  | 15 => (some (true,false,3),some (true,true,1))
  | _ => (some (true,false,1),some (false,true,16))

def code : QueueColor.Code := ⟨false,true,false,false,false,false⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (e+1) (true::zero (t+1) (true::l))) (false::r)

def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (zero (n-a+1) (true::l)) (one a (false::r))

def entry (n : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (n-1) (true::false::true::l)) (false::r)

def stack (p : ℕ) (l : Bits) := zero (p+1) (true::true::l)
def field (q : ℕ) (r : Bits) := one (q+1) (false::r)
def point (p q : ℕ) (l r : Bits) := entry p (true::l) (one q (false::r))
def home (n : ℕ) (l r : Bits) : Tape 17 :=
  L 14 (true::true::l) (field n r)

variable {n a p q : ℕ}
theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go table (testTime n) (entry n l r) (gate n (mark n) l r) := by
  have h := QueueColor.test rules hn l r
  unfold entry
  rw [show n-1=n-2+1 by omega]
  exact h

theorem prime (hn : n.Prime) (l r : Bits) :
    Go table (testTime n) (entry n l r) (gate n 0 l r) := by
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
      (L 14 (true::l) (field n r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let m := n-(i+1)+1
  let y := one (i+1) (false::r)
  have u : Go table 1 (gate n (i+1) l r)
      (L 14 (zero m (true::l)) y) := rfl
  have v := Go.sweepL (show act table 14 false=some (true,false,14) from rfl)
    m (true::l) y
  unfold y one at v
  rw [rep_add,show m+(i+1)=n+1 by unfold m;omega] at v
  exact (u.plus v).time (by unfold rewindTime m;omega)

theorem cross (p : ℕ) (l r : Bits) :
    Go table (p+2) (L 14 (true::stack p l) r) (home p l r) := by
  let y := false::r
  let x := true::true::l
  have u : Go table 2 (L 14 (true::stack p l) r)
      (L 14 (zero p x) (true::y)) := rfl
  have v := Go.sweepL (show act table 14 false=some (true,false,14) from rfl)
    p x (true::y)
  rw [rep_push] at v
  exact (u.plus v).time (by omega)

theorem launch (hn : 2≤n) (l r : Bits) :
    Go table (n+5) (home n l r) (entry (n-1) (true::l) (true::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,n=i+2 := ⟨n-2,by omega⟩
  let x := false::true::false::true::true::l
  let y := false::r
  have u : Go table 6 (home (i+2) l r) (R 16 x (one i y)) := rfl
  have v := Go.sweepR (show act table 16 true=some (false,true,16) from rfl)
    i x y
  unfold x at v
  rw [rep_push] at v
  have t : Go table 1 (R 16 (zero (i+1) (true::false::true::true::l)) y)
      (entry (i+2-1) (true::l) (true::r)) := rfl
  exact ((u.plus v).plus t).time (by omega)

theorem rightLaunch (hp : 1≤p) (hq : 1≤q) (l r : Bits) :
    Go table (q+3) (gate p 0 (true::l) (one q (false::r))) (entry q (stack (p-1) l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,p=j+1 := ⟨p-1,by omega⟩
  let x := true::false::true::stack j l
  let y := false::r
  have u : Go table 4 (gate (j+1) 0 (true::l) (one (i+1) (false::r))) (R 1 x (one i y)) := rfl
  have v := Go.sweepR (show act table 1 true=some (false,true,1) from rfl) i x y
  exact (u.plus v).time (by omega)

theorem loopOne (l r : Bits) : Go table 2 (entry 1 l r) (entry 1 l r) := rfl
theorem total : ∀ s b, (act table s b).isSome=true := by decide +kernel
end TM17.Shift
#print axioms TM17.Shift.rules
#print axioms TM17.Shift.launch
#print axioms TM17.Shift.rightLaunch
#print axioms TM17.Shift.rewind
#print axioms TM17.Shift.cross
#print axioms TM17.Shift.loopOne
#print axioms TM17.Shift.total
