import CounterSpare
import CounterTrace
/-! A four-step two-cell shift. The three-state controller uses the exact
field lengths of Relay, with the head on the zero between the fields. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.CounterWide
open Counter3 (point padded view_padded)
open LocalTrace

def table : Machine 3
  | 0 => (some (true,false,1),some (false,true,1))
  | 1 => (some (false,true,2),some (true,false,0))
  | _ => (some (true,true,0),some (true,true,2))

def pair (p q : ℕ) := point (p+1) (q+1)

theorem boot0 : run table (blank 2) 3 = some (view (point 0 2)) := by
  let init : Tape 3 := ⟨2,[false,false],false,[false]⟩
  have e : view init=blank 2 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => change [false][n]?.getD false=false; cases n <;> simp
    | negSucc j =>
      cases j with
      | zero => rfl
      | succ j => change [false][j]?.getD false=false; cases j <;> simp
  rw [←e]
  exact iterate_sound (show Go table 3 init (point 0 2) from rfl)

/-- The first three steps leave B immediately to the right of the new zero. -/
theorem partialShift (p : ℕ) (r : Bits) :
    Go table 3 (⟨0,one (p+2) [false],false,r⟩ : Tape 3)
      (⟨1,false::one p [false],true,true::r⟩ : Tape 3) := rfl

theorem shift (p q : ℕ) : Go table 4 (point (p+2) q) (point p (q+2)) := rfl

theorem grow (q : ℕ) :
    Go table (q+4) (padded 0 q 2) (point (q+2) 0) := by
  have pre : Go table 2 (padded 0 q 2) (R 2 [false] (one (q+1) [false,false])) := rfl
  have scan := Go.sweepR (show act table 2 true=some (true,true,2) from rfl)
    (q+1) [false] [false,false]
  have post : Go table 1 (R 2 (one (q+1) [false]) [false,false]) (point (q+2) 0) := rfl
  exact ((pre.plus scan).plus post).time (by omega)

theorem finish (q : ℕ) :
    run table (view (point 0 q)) (q+4+4)=some (view (point q 2)) := by
  rw [←view_padded 0 q 2]
  exact iterate_sound ((grow q).plus (shift q 0))

theorem boot : run table (blank 2) 13 = some (view (pair 1 1)) := by
  rw [show 13=3+(2+4+4) by rfl,run_add,boot0]
  exact finish 2

theorem next (q : ℕ) :
    run table (view (pair 1 q)) (q+15)=some (view (pair (q+2) 1)) := by
  have inner : Go table 4 (pair 1 q) (point 0 (q+3)) := shift 0 (q+1)
  rw [show q+15=4+(q+3+4+4) by omega,run_add,iterate_sound inner]
  exact finish (q+3)

def cost : OddClock.Cost := ⟨13, fun _ _ => 4, fun b => 2*b+1+15⟩

theorem plan : OddClock.Schedule table 2 cost (fun p q => view (pair p q)) where
  boot := boot
  inner a b := iterate_sound (shift (2*a+2) (2*b+2))
  next b := next (2*b+1)

theorem visit (a b : ℕ) :
    run table (blank 2) (OddClock.atPair cost a b) = some (view (pair (2*a+1) (2*b+1))) :=
  OddClock.visit plan _ _

theorem rowEnd (a q : ℕ) :
    slot table (pair (2*a+1) q) 5 = some (1,false) ↔ a=0 := by
  cases a with
  | zero => exact iff_of_true rfl rfl
  | succ a =>
    rw [show 2*(a+1)+1=2*a+3 by omega]
    exact iff_of_false (show some ((1:Fin 3),true)≠some (1,false) by decide) (by omega)

def record (a b : ℕ) := log table (pair (2*a+3) (2*b+3)) 4
theorem independent (a b : ℕ) : record a b=record a 0 := by
  have h := shift (2*a+2) 0
  have e : width (point (2*a+4) 0) = width (point (2*a+2) 2) := by
    simp [width,point,one,len]
  exact (same h e (one (2*b+4) [])).trans (same h e (one 4 [])).symm

theorem noPrimeSignal :
    ¬∃ test : (ℕ → Option (Read 3)) → Prop, ∀ a b,
      test (record a b) ↔ (2*a+3).Prime ∧ (2*b+3).Prime :=
  impossible independent

end TM17.CounterWide
#print axioms TM17.CounterWide.visit
#print axioms TM17.CounterWide.rowEnd
#print axioms TM17.CounterWide.noPrimeSignal
