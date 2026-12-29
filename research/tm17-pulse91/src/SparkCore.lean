import QueueColor
/-! Both work colours set to one. The controller is identical to Relay.
The two unary runs are fed into a single bounded divisor check. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
namespace TM17.Spark

def table : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (false,true,4),some (true,true,2))
  | 3 => (some (false,true,16),some (true,true,2))
  | 4 => (some (false,false,4),some (true,false,15))
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,3),some (false,true,14))
  | 10 => (some (true,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (true,false,14),some (false,false,15))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (true,false,14),some (true,true,11))

def code : QueueColor.Code := ⟨true,true,true,true,false,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

def seed (p : ℕ) := L (k:=17) 15 [false,false] (one (p+1) [false,true,true])
def block (p : ℕ) := L (k:=17) 15 [false,false] (one (p+1) [false,false])
def exit (p : ℕ) := R (k:=17) 3 (one (p+1) [false,false]) [false]
def trial (p : ℕ) := QueueColor.trial code labels 1 (p+1) [false] []

theorem openSeed (p : ℕ) : Go table (3*p+18) (seed p) (trial p) := by
  let x : Bits := [true,false,false]
  let y : Bits := [false,true,true]
  let z : Bits := [false,true,false,true]
  have pre : Go table 4 (seed p) (R 11 x (one p y)) := rfl
  have scan := Go.sweepR (show act table 11 true = some (false,true,11) from rfl) p x y
  have mid : Go table 7 (R 11 (zero p x) y) (L 7 (zero p x) z) := rfl
  have back := Go.sweepL (show act table 7 false = some (true,false,7) from rfl) p x z
  have turn : Go table 2 (L 7 x (one p z)) (R 0 [false,false] (one (p+1) z)) := rfl
  have endR := Go.sweepR (show act table 0 true = some (true,true,0) from rfl)
    (p+1) [false,false] z
  have last : Go table 4 (R 0 (one (p+1) [false,false]) z) (trial p) := rfl
  exact ((((((pre.plus scan).plus mid).plus back).plus turn).plus endR).plus last).time (by omega)

theorem openBlock (p : ℕ) : Go table (3*p+16) (block p) (exit (p+2)) := by
  let x : Bits := [true,false,false]
  let y : Bits := [false,false]
  have pre : Go table 4 (block p) (R 11 x (one p y)) := rfl
  have scan := Go.sweepR (show act table 11 true = some (false,true,11) from rfl) p x y
  let z : Bits := [false,false,false]
  have mid : Go table 7 (R 11 (zero p x) y) (L 7 (zero p x) z) := rfl
  have back := Go.sweepL (show act table 7 false = some (true,false,7) from rfl) p x z
  have turn : Go table 2 (L 7 x (one p z)) (R 0 [false,false] (one (p+1) z)) := rfl
  have endR := Go.sweepR (show act table 0 true = some (true,true,0) from rfl)
    (p+1) [false,false] z
  have last : Go table 2 (R 0 (one (p+1) [false,false]) z) (exit (p+2)) := rfl
  exact ((((((pre.plus scan).plus mid).plus back).plus turn).plus endR).plus last).time (by omega)

theorem returnSeed (p : ℕ) : Go table (4+(p+1)) (exit (p+1)) (seed p) := by
  let x : Bits := [false,false]
  let y : Bits := [false,true,true]
  have pre : Go table 4 (exit (p+1)) (L 15 (one (p+1) x) y) := rfl
  exact pre.plus (Go.sweepL (show act table 15 true = some (true,false,15) from rfl)
    (p+1) x y)

theorem fromBlank : run table (blank 0) 7 = some (view (seed 0)) := by
  have a : Go table 7 (R 0 [false,false] []) (seed 0) := rfl
  have b : view (R (k:=17) 0 [false,false] []) = blank 0 := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => exact allZero_zero 2 allZero_nil j
    | ofNat j => cases j <;> rfl
  rw [←b]
  exact iterate_sound a

end TM17.Spark
#print axioms TM17.Spark.openSeed
#print axioms TM17.Spark.openBlock
#print axioms TM17.Spark.fromBlank
