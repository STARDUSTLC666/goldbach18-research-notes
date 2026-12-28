import Socket56
/-! Two concrete compatible residue filters. Both perform every true
double-prime update. The other branch depends on the chosen filter. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Goldbach18.Port56
def skip : Row 18 := (none,none)

def filterRows (b : Bool) : Plug
  | 6 => (some (false,true,14),some (true,true,7))
  | 7 => (some (false,true,14),some (true,true,8))
  | 8 => (some (false,false,2),some (true,true,10))
  | 10 => (some (false,true,14),some (true,true,11))
  | 11 => (some (false,false,2),some (true,true,12))
  | 12 => (some (false,true,14),some (true,true,if b then 13 else 11))
  | 13 => (some (false,true,14),some (true,true,11))
  | _ => skip

def mode (b : Bool) := if b then 3 else 2
def accept (b : Bool) (n : ℕ) : Prop := n=2 ∨ n=3 ∨ n=5 ∨ (6≤n ∧ n%mode b ≠ 0)
def mark (b : Bool) : ℕ → Fin 18
  | 0 => 6
  | 1 => 7
  | 2 => 8
  | 3 => 10
  | n+4 => if n%mode b=0 then 11 else if n%mode b=1 then 12 else 13

theorem ink (b : Bool) (a : ℕ) :
    act (board (filterRows b)) (mark b a) true=some (true,true,mark b (a+1)) := by
  by_cases h : a<4
  · interval_cases a <;> cases b <;> rfl
  obtain ⟨n,rfl⟩ : ∃ n,a=n+4 := ⟨a-4,by omega⟩
  rw [show n+4+1=n+1+4 by omega,mark,mark]
  cases b <;> simp only [mode, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> first | rfl | omega

theorem edge (b : Bool) (a : ℕ) :
    (accept b (a+2) → act (board (filterRows b)) (mark b a) false=some (false,true,14)) ∧
    (¬accept b (a+2) → act (board (filterRows b)) (mark b a) false=some (false,false,2)) := by
  by_cases h : a<4
  · interval_cases a <;> cases b <;> unfold accept <;> decide +kernel
  obtain ⟨n,rfl⟩ : ∃ n,a=n+4 := ⟨a-4,by omega⟩
  rw [mark]
  cases b <;> simp only [accept,mode,Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> constructor <;> intro g <;> first | rfl | omega

theorem sweep (b : Bool) (n i : ℕ) (l r : Bits) :
    Go (board (filterRows b)) n (R (mark b i) l (one n r))
      (R (mark b (i+n)) (one n l) r) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    have x := Go.stepR (ink b i) l (one n r)
    have y := x.plus (ih (i+1) (true::l))
    unfold one at y
    rw [rep_push,show i+1+n=i+(n+1) by omega,show 1+n=n+1 by omega] at y
    exact y

theorem travels (b : Bool) (a : ℕ) (l r : Bits) :
    Go (board (filterRows b)) a (start a l r)
      (R (mark b a) (one (a+3) (false::l)) (false::r)) := by
  have h := sweep b a 0 (one 3 (false::l)) (false::r)
  unfold one at h
  rw [Nat.zero_add,rep_add] at h
  exact h

theorem works (b : Bool) : Test (filterRows b) (accept b) where
  yes a l r h := by
    exact Run.ofGo ((travels b a l r).plus (Go.stepR ((edge b a).1 h) (one (a+3) (false::l)) r))
  no a l r h := by
    have x := Go.stepL ((edge b a).2 h) (one (a+3) (false::l)) r
    have y := Go.sweepL (show act (board (filterRows b)) 2 true=some (true,false,2) from rfl)
      (a+3) (false::l) (false::r)
    have z := Go.stepL (show act (board (filterRows b)) 2 false=some (false,false,15) from rfl)
      l (one (a+3) (false::r))
    exact Run.ofGo ((((travels b a l r).plus x).plus y).plus z)

theorem boots (b : Bool) : run (board (filterRows b)) (blank 5) 32=some (pair 14 2 2) :=
  boot32 _ rfl

end Goldbach18.Port56
#print axioms Goldbach18.Port56.works
#print axioms Goldbach18.Port56.boots
