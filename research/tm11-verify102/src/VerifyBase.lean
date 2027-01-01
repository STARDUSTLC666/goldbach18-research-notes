import QueueColor
/-! Verifier for arbitrary lists of natural numbers, n ≥ 2.
At a boundary the head is on the first zero following the left guard.
A prime returns to state 0 at the next boundary. A composite stops. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Verify
open Split (testTime mark Marker)

def table : Machine 11
  | 0 => (some (false,true,8),some (true,true,1))
  | 1 => (some (false,true,7),some (false,true,1))
  | 2 => (some (true,true,2),some (true,false,9))
  | 3 => (none,some (true,true,0))
  | 4 => (some (false,false,9),some (true,true,4))
  | 5 => (some (false,false,6),some (true,false,5))
  | 6 => (some (true,false,0),some (true,false,6))
  | 7 => (some (false,true,3),some (false,true,10))
  | 8 => (some (false,true,4),some (true,true,8))
  | 9 => (some (false,true,2),some (false,false,5))
  | _ => (some (true,true,2),some (true,true,10))

def code : QueueColor.Code := ⟨false,false,true,true,true,false⟩
def labels : QueueColor.Labels 11 := ⟨1,2,3,4,5,6,0,7,8,9,9,10⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

variable {n : ℕ}
def gate (n a : ℕ) (l r : Bits) :=
  R (k:=11) 3 (zero (n-a+1) (true::l)) (zero a (true::r))

def trial (n : ℕ) (l r : Bits) :=
  R (k:=11) 2 (one (n-1) (false::false::true::l)) (true::r)

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go table (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test rules hn l r

def start (l r : Bits) := R (k:=11) 0 (true::l) r
def frame (n : ℕ) (r : Bits) := zero (n+1) (true::r)
def cost (n : ℕ) := n+3+testTime n

theorem load (hn : 2≤n) (l r : Bits) :
    Go table (n+3) (start l (frame n r)) (trial n l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  have path : Go table 4 (start l (frame (k+2) r))
      (R 2 (false::false::true::l) (zero (k+1) (true::r))) := rfl
  have scan := Go.sweepR (show act table 2 false=some (true,true,2) from rfl)
    (k+1) (false::false::true::l) (true::r)
  exact (path.plus scan).time (by omega)

theorem check (hn : 2≤n) (l r : Bits) :
    Go table (cost n) (start l (frame n r)) (gate n (mark n) l r) :=
  (load hn l r).plus (test hn l r).2

theorem accept (p : n.Prime) (l r : Bits) :
    Go table (cost n+1) (start l (frame n r)) (start (frame n l) r) := by
  have path := check p.two_le l r
  rw [(test p.two_le l r).1.zero.mpr p] at path
  have st : Go table 1 (gate n 0 l r) (start (frame n l) r) := rfl
  exact path.plus st

theorem reject (hn : 2≤n) (b : ¬n.Prime) (l r : Bits) :
    step table (view (gate n (mark n) l r))=none := by
  have nz : mark n≠0 := fun e => b ((test hn l r).1.zero.mp e)
  cases e : mark n with
  | zero => contradiction
  | succ i => rfl

theorem gateRead (n a i : ℕ) (l r : Bits) (hi : i≤a) :
    (view (gate n a l r)).2 i=true ↔ i=a := by
  have eq : (view (gate n a l r)).2 i=(zero a (true::r))[i]?.getD false := by
    cases i with
    | zero => rfl
    | succ j =>
      change (zero a (true::r)).tail[j]?.getD false=_
      rw [List.getElem?_tail]
  rw [eq]
  change (rep false a (rep true 1 r))[i]?.getD false=true ↔ _
  simp only [read_rep,Bool.false_eq_true,and_true,and_false,false_or]
  omega

theorem blankDrift (t : ℕ) : run table (blank 0) t≠none := by
  have v (u : ℕ) : Go table (u+4) (vacant 0) (R 2 (one u [false,false]) []) := by
    induction u with
    | zero => rfl
    | succ u ih =>
      have st : Go table 1 (R 2 (one u [false,false]) [])
          (R 2 (one (u+1) [false,false]) []) := rfl
      exact ih.plus st
  have path := iterate_sound (v t)
  intro bad
  rw [view_vacant,run_add,bad] at path
  contradiction

end TM17.Verify
#print axioms TM17.Verify.check
#print axioms TM17.Verify.accept
#print axioms TM17.Verify.reject
#print axioms TM17.Verify.gateRead
#print axioms TM17.Verify.blankDrift
