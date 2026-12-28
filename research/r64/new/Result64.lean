import Bundle64
import FourRequired64
import FastGMore64
import FastKMore64
import MidGMore64
import MidKMore64
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def drops : Tripdrop
  | .one, .g => oneGList
  | .one, .k => oneKList
  | .fast, .g => fastGList
  | .fast, .k => fastKList
  | .mid, .g => midGList
  | .mid, .k => midKList
  | _, .all => []

def sizes : Lengths
  | .one, .g => 466
  | .one, .k => 71
  | .fast, .g => 493
  | .fast, .k => 67
  | .mid, .g => 517
  | .mid, .k => 63
  | _, .all => 0

theorem checked : CheckedDrops nets drops sizes := by
  intro s b e
  cases s <;> cases b
  · exact oneGCount
  · exact oneKCount
  · exact (e rfl).elim
  · exact fastGCount
  · exact fastKCount
  · exact (e rfl).elim
  · exact midGCount
  · exact midKCount
  · exact (e rfl).elim

theorem safe : SafeDrops drops := by
  intro s b e
  cases s <;> cases b
  · exact oneGOut
  · exact oneKOut
  · exact (e rfl).elim
  · exact fastGOut
  · exact fastKOut
  · exact (e rfl).elim
  · exact midGOut
  · exact midKOut
  · exact (e rfl).elim

theorem result : DropReport nets drops 93367 17404203 83757 :=
  dropFinish intermediate checked safe

theorem improvement : DropGain nets drops 93367 17404203 :=
  dropGain smaller result

open scoped Classical in
theorem numbers :
    ((trimmed nets drops).image machine).card=93367 ∧
    ((remaining nets drops).image machine).card=17497570 ∧
    ((Four62.«universe» \ remaining nets drops).image machine).card=4157043857 ∧
    ((earlier \ remaining nets drops).image machine).card=24976535 ∧
    ∀ M ∈ (Four62.«universe» \ remaining nets drops).image machine, ∀ a z, ¬Spec M a 14 z :=
  ⟨result.threeMachines,result.totalMachines,result.ruledOut,improvement.total,result.bad⟩

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.checked
#print axioms Goldbach18.Cuts64.safe
#print axioms Goldbach18.Cuts64.result
#print axioms Goldbach18.Cuts64.improvement
#print axioms Goldbach18.Cuts64.numbers
