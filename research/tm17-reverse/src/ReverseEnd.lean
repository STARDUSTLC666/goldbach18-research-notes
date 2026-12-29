import ReverseReject
/-! When the left count has reached one, the dispatch sees F0 at
the divider. A single extra sweep then stops at C0. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Reverse

variable (g : Bool)

def terminal (q : ℕ) (l r : Bits) :=
  R (k:=17) 2 l (false::false::one (q+5) (false::false::r))

theorem exhausted (q : ℕ) (l r : Bits) :
    Go (table g) (2*q+22) (point 1 q l r) (terminal q l r) := by
  let x := false::false::false::l
  let y := false::false::r
  have u : Go (table g) 12 (point 1 q l r)
      (R 3 (one 3 x) (one (q+1) y)) := by cases g <;> rfl
  have a := Go.stepR (show act (table g) 3 true=some (true,true,4) by cases g <;> rfl)
    (one 3 x) (one q y)
  have b := Go.sweepR (show act (table g) 4 true=some (true,true,4) by cases g <;> rfl)
    q (one 4 x) y
  have top := (u.plus a).plus b
  unfold one at top
  rw [rep_add] at top
  have c := rewind g x r (q+3)
  have d : Go (table g) 2 (L 14 x (one (q+4) y)) (terminal q l r) :=
    by cases g <;> rfl
  exact ((top.plus c).plus d).time (by omega)

theorem stop (q : ℕ) (l r : Bits) : step (table g) (view (terminal q l r))=none :=
  by cases g <;> rfl

def drift (p q : ℕ) (l t : Bits) :=
  R (k:=17) 0 (false::false::one (q+1) (false::one (p+1)
    (false::false::false::l))) t

theorem pass (p q : ℕ) (l r : Bits) :
    Go (table g) 2 (right p q 0 l r) (drift p q l r) := by cases g <;> rfl

theorem forever (t : ℕ) (l : Bits) :
    Go (table g) t (R 0 l []) (R 0 (one t l) []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ih.plus (show Go (table g) 1 (R 0 (one t l) []) (R 0 (one (t+1) l) [])
      by cases g <;> rfl)

end TM17.Reverse
#print axioms TM17.Reverse.exhausted
#print axioms TM17.Reverse.stop
#print axioms TM17.Reverse.forever
