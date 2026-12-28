import Wheel68
/-! Exact write-back times. Both reject branches share the A sweep
from the last retained cell of the right input. All three branches
share the final K sweep back to the left. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace TM17.Wheel
variable (v : Bool)

def leftStack (p : ℕ) (l : Bits) := one p (false::false::l)
def gap (p : ℕ) (l : Bits) := false::false::leftStack p l
def stack (p q : ℕ) (l : Bits) := one q (gap p l)
def back (p q : ℕ) (l r : Bits) := L (0 : Fin 17) (stack p q l) (true::false::r)

theorem rewind (p : ℕ) (l r : Bits) :
    Go (table v) (p+1) (L 10 (leftStack p l) r)
      (R 8 (false::false::l) (one p r)) := by
  have k := Go.sweepL (show act (table v) 10 true=some (true,false,10) from rfl)
    p (false::false::l) r
  have last : Go (table v) 1 (L 10 (false::false::l) (one p r))
      (R 8 (false::false::l) (one p r)) := rfl
  exact k.plus last

theorem decrement (p q : ℕ) (hp : 1≤p) (l r : Bits) :
    Go (table v) (p+q+3) (back p q l r)
      (pairTape 8 (p-1) (q+1) (false::l) r) := by
  have a := Go.sweepL (show act (table v) 0 true=some (true,false,0) from rfl)
    q (gap p l) (true::false::r)
  rw [rep_push] at a
  let tail := false::one (q+2) (false::r)
  have bridge : Go (table v) 2 (L 0 (gap p l) (one (q+1) (false::r)))
      (L 10 (leftStack p l) tail) := rfl
  unfold pairTape
  rw [Nat.sub_add_cancel hp]
  exact ((a.plus bridge).plus (rewind v p l tail)).time (by omega)

theorem failFirst (p q : ℕ) (l r : Bits) :
    Go (table v) (q+2) (R 6 (false::leftStack p l) (one (q+1) (false::false::r)))
      (back p q l r) := by
  have init : Go (table v) 1
      (R 6 (false::leftStack p l) (one (q+1) (false::false::r)))
      (R 7 (gap p l) (one q (false::false::r))) := rfl
  have h := Go.sweepR (show act (table v) 7 true=some (true,true,7) from rfl)
    q (gap p l) (false::false::r)
  have last : Go (table v) 1 (R 7 (stack p q l) (false::false::r)) (back p q l r) := rfl
  exact ((init.plus h).plus last).time (by omega)

theorem failSecond (p q : ℕ) (l r : Bits) :
    Go (table v) 2 (R 6 (false::stack p q l) (false::r)) (back p q l r) := rfl

theorem combine (p q : ℕ) (hq : 1≤q) (l r : Bits) :
    Go (table v) (p+q+9) (R 8 (false::stack p q l) (false::false::false::r))
      (pairTape 8 (p+q) 2 (false::l) r) := by
  obtain ⟨b,rfl⟩ : ∃ b,q=b+1 := ⟨q-1,by omega⟩
  let tail := false::true::true::true::false::r
  have init : Go (table v) 7 (R 8 (false::stack p (b+1) l) (false::false::false::r))
      (L 12 (stack p b l) tail) := by cases v <;> rfl
  have m := Go.sweepL (show act (table v) 12 true=some (true,false,12) from rfl)
    b (gap p l) tail
  have bridge : Go (table v) 2 (L 12 (gap p l) (one b tail))
      (L 10 (leftStack p l) (one (b+2) tail)) := rfl
  have endStep := rewind v p l (one (b+2) tail)
  unfold one at endStep
  rw [rep_add,show p+(b+2)=p+(b+1)+1 by omega] at endStep
  exact (((init.plus m).plus bridge).plus endStep).time (by omega)

theorem twoTests {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (a : passes p) (l r : Bits) :
    Go (table v) (p+q+4) (pairTape 8 p q l r)
      (R (outlet q) (false::stack p q l) r) := by
  have first := scan v p hp (false::l) (one (q+1) (false::r))
  rw [outlet,ite_eq_left a] at first
  have second := scan v q hq (false::leftStack p l) r
  exact (first.plus second).time (by omega)

theorem leftMiss {p : ℕ} (hp : 2≤p) (q : ℕ) (a : ¬passes p) (l r : Bits) :
    Go (table v) (2*(p+q)+7) (pairTape 8 p q l (false::r))
      (pairTape 8 (p-1) (q+1) (false::l) r) := by
  have first := scan v p hp (false::l) (one (q+1) (false::false::r))
  rw [outlet,ite_eq_right a] at first
  exact ((first.plus (failFirst v p q l r)).plus
    (decrement v p q (by omega) l r)).time (by omega)

theorem rightMiss {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : ¬passes q)
    (l r : Bits) :
    Go (table v) (2*(p+q)+9) (pairTape 8 p q l (false::r))
      (pairTape 8 (p-1) (q+1) (false::l) r) := by
  have t := twoTests v hp hq a l (false::r)
  rw [outlet,ite_eq_right b] at t
  exact ((t.plus (failSecond v p q l r)).plus
    (decrement v p q (by omega) l r)).time (by omega)

theorem bothPass {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : passes q)
    (l r : Bits) :
    Go (table v) (2*(p+q)+13) (pairTape 8 p q l (false::false::false::r))
      (pairTape 8 (p+q) 2 (false::l) r) := by
  have t := twoTests v hp hq a l (false::false::false::r)
  rw [outlet,ite_eq_left b] at t
  exact (t.plus (combine v p q (by omega) l r)).time (by omega)

end TM17.Wheel
#print axioms TM17.Wheel.leftMiss
#print axioms TM17.Wheel.rightMiss
#print axioms TM17.Wheel.bothPass
