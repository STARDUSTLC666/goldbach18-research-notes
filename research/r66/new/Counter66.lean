import Grow64
/-! Binary carries in two different spacings on a one-sided work area.
Neither a repeated configuration nor any upper bound on a run is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 14000
namespace Goldbach18.Counter66
open Cross49 Patch60 Masks61 Change62

/-- A plain counter (false) or one blank cell between digits (true).
The first three moves on C(3,2) and the two kinds of return are shared. -/
def core (d : Bool) : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (none,some (true,true,6))
  | 6 => (some (true,true,12),some (false,true,7))
  | 7 => (some (false,false,10),none)
  | 10 => if d then (some (false,false,11),some (true,false,11))
      else (some (false,false,6),none)
  | 11 => if d then (some (false,false,6),some (true,false,12)) else (none,none)
  | 12 => (some (false,true,12),some (true,false,10))
  | 14 => (none,some (true,true,0))
  | _ => (none,none)

def dist (d : Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => dist d n + (if d then 2 else 1)

def digits (d : Bool) : Bits → Bits
  | [] => []
  | b::l => if d then false::b::digits d l else b::digits d l

/-- State G inspects a digit. There are n cleared digits to its right.
The marker 1 shields the untouched suffix r. -/
def frame (d : Bool) (n : ℕ) (b : Bool) (l r : Bits) :=
  R (6 : Fin 18) (digits d l) (b :: rep false (dist d (n+1)) (true :: r))

lemma written (d : Bool) (n : ℕ) (l : Bits) :
    ∃ b u, rep false (dist d n) (true::digits d l)=b::digits d u := by
  induction n with
  | zero => exact ⟨true,l,rfl⟩
  | succ n ih =>
    obtain ⟨b,u,e⟩ := ih
    refine ⟨false,b::u,?_⟩
    cases d
    · change false::rep false (dist false n) (true::digits false l)=_
      rw [e]
      rfl
    · change false::false::rep false (dist true n) (true::digits true l)=_
      rw [e]
      rfl

/-- A 1 clears its digit and moves one position towards the blank end. -/
theorem carry (d : Bool) (n : ℕ) (l r : Bits) :
    Go (core d) (if d then 4 else 3)
      (frame d n true l r) (frame d (n+1) (l.headD false) l.tail r) := by
  cases d <;> cases l <;> rfl

/-- A 0 becomes a 1 and the head resets to the units digit. -/
theorem reset (d : Bool) (n : ℕ) (l r : Bits) :
    ∃ b u, Go (core d) (1+dist d (n+1)+(if d then 3 else 2))
      (frame d n false l r) (frame d 0 b u r) := by
  have a : Go (core d) 1 (frame d n false l r)
      (R 12 (true::digits d l) (rep false (dist d (n+1)) (true::r))) := rfl
  have f := Go.sweepR (show act (core d) 12 false=some (false,true,12) from rfl)
    (dist d (n+1)) (true::digits d l) (true::r)
  have t : Go (core d) (if d then 3 else 2)
      (R 12 (rep false (dist d (n+1)) (true::digits d l)) (true::r))
      (L 6 (rep false (dist d n) (true::digits d l)) (rep false (dist d 1) (true::r))) := by
    cases d <;> rfl
  obtain ⟨b,u,e⟩ := written d n l
  rw [e] at t
  exact ⟨b,u,(a.plus f).plus t⟩

theorem progress (d : Bool) (n : ℕ) (b : Bool) (l r : Bits) :
    ∃ t n' b' l', 0<t ∧ Go (core d) t (frame d n b l r) (frame d n' b' l' r) := by
  cases b with
  | false =>
    obtain ⟨c,u,h⟩ := reset d n l r
    exact ⟨_,0,c,u,by omega,h⟩
  | true => exact ⟨_,n+1,_,_,by split <;> decide,carry d n l r⟩

end Goldbach18.Counter66
#print axioms Goldbach18.Counter66.written
#print axioms Goldbach18.Counter66.carry
#print axioms Goldbach18.Counter66.reset
#print axioms Goldbach18.Counter66.progress
