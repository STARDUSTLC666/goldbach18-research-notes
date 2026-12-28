import Tape68
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked for the split
17-state controller, two unused J0 and Q0 instructions and the TM17 tape semantics.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Dual

abbrev Slot := Option (Move 17)
abbrev Hole := Slot × Slot
def idle : Hole := (none,none)

/-- A through P are unchanged labels. State 16 is the old R, renamed Q.
The old Q is deleted. D0, D1, K0 and the old R0 change. J0 and Q0 are free. -/
def table (o : Hole) : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (true,false,1),some (false,true,2))
  | 3 => (some (false,true,14),some (true,false,15))
  | 4 => (some (false,false,6),none)
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (o.1,some (true,true,16))
  | 10 => (some (true,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (false,true,9),some (true,true,12))
  | 15 => (some (false,false,3),some (true,false,15))
  | _ => (o.2,some (true,true,2))

/-- Test divisor e+1 of n=e+t+2. -/
def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (e+1) (one (t+2) (false::l))) (false::r)

/-- The current residue is a, and the trial divisor is a+b+1. -/
def counter (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 8 (one t (false::l)) (one s (false::one b (false::one a (false::r))))

variable (o : Hole)

theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go (table o) (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  have start : Go (table o) 2 (trial e t l r)
      (L 6 (zero e (one (t+2) (false::l))) (false::false::r)) := rfl
  have scan := Go.sweepL (show act (table o) 6 false=some (true,false,6) from rfl)
    e (one (t+2) (false::l)) (false::false::r)
  have last : Go (table o) 2 (L 6 (one (t+2) (false::l)) (one e (false::false::r)))
      (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

/-- E0 and M0 have the same action. Start the common return at G. -/
def back (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 6 (zero b (true::zero s (one (t+1) (false::l)))) (false::one a (false::r))

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go (table o) (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have g := Go.sweepL (show act (table o) 6 false=some (true,false,6) from rfl)
    b (true::zero s x) y
  have shift : Go (table o) 1 (L 6 (true::zero s x) (one b y))
      (L 7 (zero s x) (false::one b y)) := rfl
  have h := Go.sweepL (show act (table o) 7 false=some (true,false,7) from rfl)
    s x (false::one b y)
  have finish : Go (table o) 1 (L 7 x (one s (false::one b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go (table o) (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have first : Go (table o) 1 (counter a (b+1) s (t+1) l r)
      (R 11 x (one s (false::one (b+1) y))) := rfl
  have scan := Go.sweepR (show act (table o) 11 true=some (false,true,11) from rfl)
    s x (false::one (b+1) y)
  have shift : Go (table o) 1 (R 11 (zero s x) (false::one (b+1) y))
      (R 5 (true::zero s x) (one (b+1) y)) := rfl
  have advance := Go.sweepR (show act (table o) 5 true=some (false,true,5) from rfl)
    (b+1) (true::zero s x) y
  have bridge : Go (table o) 2 (R 5 (zero (b+1) (true::zero s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) :
    Go (table o) (2*(s+a)+9)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::false::one a (false::r)
  have first : Go (table o) 1 (counter a 0 s (t+1) l r)
      (R 11 x (one s y)) := rfl
  have scan := Go.sweepR (show act (table o) 11 true=some (false,true,11) from rfl)
    s x y
  have shift : Go (table o) 4 (R 11 (zero s x) y)
      (R 1 (false::true::zero s x) (one a (false::r))) := rfl
  have advance := Go.sweepR (show act (table o) 1 true=some (false,true,1) from rfl)
    a (false::true::zero s x) (false::r)
  rw [rep_push] at advance
  have bridge : Go (table o) 2 (R 1 (zero (a+1) (true::zero s x)) (false::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o 0 a s t l r)).time (by omega)

end TM17.Dual
#print axioms TM17.Dual.beginTrial
#print axioms TM17.Dual.increment
#print axioms TM17.Dual.wrap
