import Tape68
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked for the split
unary divisor register and parametric 17-state controller at round 78.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Cap

/-- C0 is a genuine missing action. The six rows D, M, N, O, P, Q are
completely unconstrained in the arithmetic proof. -/
abbrev Hole := Machine 17
def table (o : Hole) : Machine 17
  | 0 => (some (true,true,8),some (true,true,0))
  | 1 => (some (false,false,2),some (true,true,1))
  | 2 => (none,some (false,false,5))
  | 3 => o 3
  | 4 => (some (true,false,10),some (true,true,4))
  | 5 => (some (false,false,6),some (true,false,5))
  | 6 => (some (true,false,6),some (true,false,7))
  | 7 => (some (false,true,0),some (true,true,9))
  | 8 => (some (false,true,3),some (false,true,11))
  | 9 => (some (false,true,4),some (false,true,9))
  | 10 => (some (false,true,1),some (false,false,5))
  | 11 => (some (true,true,1),some (true,true,11))
  | i => o i

/-- Test divisor e+1 of n=e+t+2. -/
def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (one (e+1) (false::one (t+1) (false::l))) (false::r)

/-- The current residue is a, and the trial divisor is a+b+1. -/
def counter (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 7 (one t (false::l)) (one s (false::one b (false::one a (false::r))))

variable (o : Hole)

theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go (table o) (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  have start : Go (table o) 2 (trial e t l r)
      (L 5 (one e (false::one (t+1) (false::l))) (false::false::r)) := rfl
  have scan := Go.sweepL (show act (table o) 5 true=some (true,false,5) from rfl)
    e (false::one (t+1) (false::l)) (false::false::r)
  have last : Go (table o) 2 (L 5 (false::one (t+1) (false::l)) (one e (false::false::r)))
      (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

/-- C1 and K1 have the same action. Start the common return at F. -/
def back (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 5 (one b (false::zero s (one (t+1) (false::l)))) (false::one a (false::r))

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go (table o) (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have g := Go.sweepL (show act (table o) 5 true=some (true,false,5) from rfl)
    b (false::zero s x) y
  have shift : Go (table o) 1 (L 5 (false::zero s x) (one b y))
      (L 6 (zero s x) (false::one b y)) := rfl
  have h := Go.sweepL (show act (table o) 6 false=some (true,false,6) from rfl)
    s x (false::one b y)
  have finish : Go (table o) 1 (L 6 x (one s (false::one b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go (table o) (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have first : Go (table o) 1 (counter a (b+1) s (t+1) l r)
      (R 9 x (one s (false::one (b+1) y))) := rfl
  have scan := Go.sweepR (show act (table o) 9 true=some (false,true,9) from rfl)
    s x (false::one (b+1) y)
  have shift : Go (table o) 1 (R 9 (zero s x) (false::one (b+1) y))
      (R 4 (false::zero s x) (one (b+1) y)) := rfl
  have advance := Go.sweepR (show act (table o) 4 true=some (true,true,4) from rfl)
    (b+1) (false::zero s x) y
  have bridge : Go (table o) 2 (R 4 (one (b+1) (false::zero s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) :
    Go (table o) (2*(s+a)+9)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::false::one a (false::r)
  have first : Go (table o) 1 (counter a 0 s (t+1) l r)
      (R 9 x (one s y)) := rfl
  have scan := Go.sweepR (show act (table o) 9 true=some (false,true,9) from rfl)
    s x y
  have shift : Go (table o) 4 (R 9 (zero s x) y)
      (R 1 (true::false::zero s x) (one a (false::r))) := rfl
  have advance := Go.sweepR (show act (table o) 1 true=some (true,true,1) from rfl)
    a (true::false::zero s x) (false::r)
  rw [rep_push] at advance
  have bridge : Go (table o) 2 (R 1 (one (a+1) (false::zero s x)) (false::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o 0 a s t l r)).time (by omega)

end TM17.Cap
#print axioms TM17.Cap.beginTrial
#print axioms TM17.Cap.increment
#print axioms TM17.Cap.wrap
