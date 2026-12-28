import Sparse
/-! A concrete sparse controller with a free Q1. It implements the full
left rejection. The right prime and composite branches coincide after
different delays. All statements describe the entire tape. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Sparse
open Split (mark testTime)

def ctrl (u : Hole) : Ctrl :=
  ⟨(some (false,true,2),some (true,true,9)), some (false,true,2),
   (some (true,false,15),some (false,false,9)), some (true,false,2),
   (some (false,false,15),some (true,true,14)),u⟩

variable (u : Hole) {a n p q : ℕ}

def boundary (n : ℕ) (l r : Bits) := R (k:=17) 2 (zero (n+1) (true::l)) (true::r)
def returnWord (n : ℕ) (l r : Bits) := L (k:=17) 15 (zero n (true::l)) (true::r)
def focus (n : ℕ) (l r : Bits) := R (k:=17) 1 (zero (n-1) (true::false::true::l)) (true::r)

theorem locate (ha : a+1 ≤ n) (l r : Bits) :
    Go (table (ctrl u)) (a+1) (gate n (a+1) l r) (boundary n l r) := by
  let x := zero (n-(a+1)+1) (true::l)
  have shift : Go (table (ctrl u)) 1 (gate n (a+1) l r)
      (R 2 (false::x) (zero a (true::r))) := rfl
  have sweep := Go.sweepR (show act (table (ctrl u)) 2 false=some (false,true,2) from rfl)
    a (false::x) (true::r)
  change Go _ _ _ (R 2 (zero a (zero (n-(a+1)+1+1) (true::l))) _) at sweep
  unfold zero at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)

theorem restart (hn : 2≤n) (l r : Bits) :
    Go (table (ctrl u)) (2*n+1) (returnWord n l r) (focus (n-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  have sweep := Go.sweepL (show act (table (ctrl u)) 15 false=some (false,false,15) from rfl)
    (k+2) (true::l) (true::r)
  have turn : Go (table (ctrl u)) 3 (L 15 (true::l) (zero (k+2) (true::r)))
      (R 1 (true::false::true::l) (zero k (true::r))) := rfl
  have home := Go.sweepR (show act (table (ctrl u)) 1 false=some (false,true,1) from rfl)
    k (true::false::true::l) (true::r)
  exact ((sweep.plus turn).plus home).time (by omega)

theorem slide (hn : 2≤n) (ha : a+1 ≤ n) (l r : Bits) :
    Go (table (ctrl u)) (a+1+2*n+9)
      (gate n (a+1) l (false::r)) (focus (n-1) l (false::false::r)) := by
  have turn : Go (table (ctrl u)) 8 (boundary n l (false::r))
      (returnWord n l (false::false::r)) := rfl
  exact (((locate u ha l (false::r)).plus turn).plus (restart u hn _ _)).time (by omega)

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table (ctrl u)) (testTime p+(mark p+2*p+9))
      (pair p q l r) (pair (p-1) (q+1) l r) := by
  have source := left (ctrl u) hp q l r
  have h := (test (ctrl u) hp l r).1
  have ne : mark p ≠ 0 := fun g => bad (h.zero.mp g)
  have lt := h.proper
  obtain ⟨a,e⟩ : ∃ a, mark p=a+1 := ⟨mark p-1,by omega⟩
  rw [e] at source ⊢
  exact source.plus (slide u hp (a:=a) (by omega) l (zero q (true::true::r)))

def delay (a : ℕ) := if a = 0 then 2 else a

theorem rightJoin (ha : a ≤ n) (l r : Bits) :
    Go (table (ctrl u)) (delay a) (gate n a l (true::r))
      (boundary n l (true::r)) := by
  cases a with
  | zero => rfl
  | succ a => exact locate u ha l (true::r)

theorem foldRight (hn : 2≤n) (ha : a ≤ n) (l r : Bits) :
    Go (table (ctrl u)) (delay a+2*n+5) (gate n a l (true::r))
      (focus (n-1) l (false::false::r)) := by
  have turn : Go (table (ctrl u)) 4 (boundary n l (true::r))
      (returnWord n l (false::false::r)) := rfl
  exact (((rightJoin u ha l r).plus turn).plus (restart u hn _ _)).time (by omega)

theorem afterRight (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go (table (ctrl u)) (testTime p+(q+2)+testTime q+(delay (mark q)+2*q+5))
      (pair p q l r) (focus (q-1) (zero (p+1) (true::l)) (false::false::r)) := by
  have lt := (test (ctrl u) hq l r).1.proper
  exact (right (ctrl u) hp hq l r).plus (foldRight u hq (by omega) _ _)
end TM17.Sparse
#print axioms TM17.Sparse.leftComposite
#print axioms TM17.Sparse.rightJoin
#print axioms TM17.Sparse.afterRight
