import Fix45
/-! A fixed 11-state control unit for the 18-state challenge. The other
seven rows may use the control unit itself. They are entered at G on the
fourth cell, with the first three symbols all still present. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
namespace Goldbach18.Port56
abbrev Plug := ℕ → Row 18

def board (f : Plug) : Machine 18 := fun i =>
  match i.val with
  | 0 => (some (true,true,15),some (true,false,5))   -- A
  | 1 => (some (false,false,0),some (true,true,6))   -- B
  | 2 => (some (false,false,15),some (true,false,2)) -- C
  | 3 => (some (false,false,5),some (false,true,16)) -- D
  | 4 => (some (true,false,1),some (false,false,9))  -- E
  | 5 => (some (true,false,16),some (false,true,14)) -- F
  | 9 => (some (true,false,15),some (true,false,9))  -- J
  | 14 => (some (false,true,3),some (true,true,17))  -- O
  | 15 => (some (false,true,14),some (true,false,2)) -- P
  | 16 => (some (true,false,4),some (true,true,16))  -- Q
  | 17 => (none,some (true,true,1))                   -- R
  | j => f j

variable (f : Plug)
def left (p q : ℕ) (l r : Bits) :=
  R (14 : Fin 18) (false::l) (false::one (p+1) (false::one (q+1) (false::r)))
def right (p q : ℕ) (l r : Bits) :=
  R (14 : Fin 18) (false::one (q+1) (false::one (p+1) (false::false::l))) r

theorem unit (q : ℕ) :
    run (board f) (pair 14 1 q) 6 = some (output 17 (q+1)) := by
  have h : Go (board f) 6 (pairTape 14 1 q [] [])
      (R 17 [true,false,false] (false::one (q+1) [false])) := rfl
  have g := iterate_sound h
  rwa [view_pairTape allZero_nil allZero_nil,Gate45.output_view] at g

theorem halt (n : ℕ) : step (board f) (output 17 n)=none := output_halt rfl _

theorem across (n : ℕ) (l r : Bits) :
    Go (board f) (n+2) (L 15 (one (n+1) (false::l)) r)
      (L 15 l (false::one (n+1) r)) := by
  have a := Go.stepL (show act (board f) 15 true=some (true,false,2) from rfl)
    (one n (false::l)) r
  have b := Go.sweepL (show act (board f) 2 true=some (true,false,2) from rfl)
    n (false::l) (true::r)
  have c := Go.stepL (show act (board f) 2 false=some (false,false,15) from rfl)
    l (one (n+1) r)
  rw [rep_push] at b
  exact ((a.plus b).plus c).time (by omega)

lemma turn (l r : Bits) : Go (board f) 4
    (R 14 (false::true::l) (false::false::r))
    (L 4 (true::l) (true::true::false::r)) := rfl
theorem ordinary (a q : ℕ) (l r : Bits) :
    Go (board f) (2*(a+1)+5) (left (a+1) q l r)
      (pairTape 14 a (q+1) (false::l) r) := by
  let T := one (q+1) (false::r)
  have first :=  Go.stepR (show act (board f) 14 false=some (false,true,3) from rfl) (false::l) (one (a+1+1) (false::T))
  have g := Go.stepR (show act (board f) 3 true=some (false,true,16) from rfl) (false::false::l) (one (a+1) (false::T))
  have h := Go.sweepR (show act (board f) 16 true=some (true,true,16) from rfl) (a+1) (false::false::false::l) (false::T)
  have x := Go.stepL (show act (board f) 16 false=some (true,false,4) from rfl) (one (a+1) (false::false::false::l)) T
  have d := Go.stepL (show act (board f) 4 true=some (false,false,9) from rfl) (one a (false::false::false::l)) (true::T)
  have e := Go.sweepL (show act (board f) 9 true=some (true,false,9) from rfl) a (false::false::false::l) (false::true::T)
  have j := Go.stepL (show act (board f) 9 false=some (true,false,15) from rfl) (false::false::l) (one a (false::true::T))
  have m := Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl) (false::l) (true::one a (false::true::T))
  exact (((((((first.plus g).plus h).plus x).plus d).plus e).plus j).plus m).time (by omega)

theorem temporary (p q : ℕ) (l r : Bits) :
    Go (board f) (4+p+q+5) (right p q l (false::false::r))
      (left (p+q+1) 1 l r) := by
  let T := one (p+1) (false::false::l)
  let V := true::true::false::r
  have first :=  turn f (one q (false::T)) r
  have g := Go.stepL (show act (board f) 4 true=some (false,false,9) from rfl) (one q (false::T)) V
  have h := Go.sweepL (show act (board f) 9 true=some (true,false,9) from rfl) q (false::T) (false::V)
  have j := Go.stepL (show act (board f) 9 false=some (true,false,15) from rfl) T (one q (false::V))
  have z := across f p (false::l) (true::one q (false::V))
  have m := Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl) l (false::one (p+q+2) (false::V))
  have w := (((first.plus g).plus h).plus j).plus z
  have sum : one (p+1) (true::one q (false::V)) = one (p+q+2) (false::V) := by
    change one (p+1) (one (q+1) (false::V)) = _
    unfold one; rw [rep_add,show p+1+(q+1)=p+q+2 by omega]
  rw [sum] at w
  exact (w.plus m).time (by omega)

theorem combined (p q : ℕ) (l r : Bits) :
    Go (board f) (4+3*p+3*q+12) (right p q l (false::false::r))
      (pairTape 14 (p+q) 2 (false::l) r) := by
  exact ((temporary f p q l r).plus (ordinary f (p+q) 1 l r)).time (by omega)

end Goldbach18.Port56
#print axioms Goldbach18.Port56.unit
#print axioms Goldbach18.Port56.halt
#print axioms Goldbach18.Port56.ordinary
#print axioms Goldbach18.Port56.combined
