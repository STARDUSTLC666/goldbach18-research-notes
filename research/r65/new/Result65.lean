import FastGuard65
import MidGuard65
import Exhaust65
/-! Complete exclusion of all three-change cases in the R62 space. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 22000
namespace Goldbach18.Tree65
open Cross49 Masks61 Rows65

theorem penultimate : Rows65.Report fastRows midRows 511 :=
  Rows65.finish fastCount midCount fastGuard midGuard

theorem noFast : Rejects .fast fastRows := by
  intro w z h e
  exact FinishMask64.done (s:=.fast) (w:=w) (z:=z) fastGone h e

theorem noMid : Rejects .mid midRows := by
  intro w z h e
  exact FinishMask64.done (s:=.mid) (w:=w) (z:=z) midGone h e

theorem result : Exhausted := exhaust penultimate noFast noMid

theorem requireAll {w : Word} {z : Fin 18} (h : w ∈ Four62.«universe»)
    (v : Valid (machine w) 14 z) :
    w 12≠59 ∧ w 20≠64 ∧ w 22≠56 ∧ w 24≠56 :=
  result.forceFour h v

theorem noThree {w : Word} (h : w ∈ Four62.«universe»)
    (q : w 12=59 ∨ w 20=64 ∨ w 22=56 ∨ w 24=56) (a z : Fin 18) :
    ¬Spec (machine w) a 14 z :=
  result.noThree h q a z

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.penultimate
#print axioms Goldbach18.Tree65.noFast
#print axioms Goldbach18.Tree65.noMid
#print axioms Goldbach18.Tree65.result
#print axioms Goldbach18.Tree65.requireAll
#print axioms Goldbach18.Tree65.noThree
