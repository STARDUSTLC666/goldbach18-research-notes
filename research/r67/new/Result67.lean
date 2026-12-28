import OneHit67
import FastHit67
import MidHit67
import Subtract67
/-! The graph exclusions also cover the six exceptional Single tables.
The combined count only subtracts new Fast and Mid exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 25000
namespace Goldbach18.Hits67
open Masks61 Cross49 Four62 Cuts64 Rows65 Finset

theorem singleSix {w : Word} {z : Fin 18} (h : w ∈ space (plan .one true true))
    (u : Join63.proj w ∈ Sets66.tail6) : ¬Valid (machine w) 14 z := by
  rw [←one67Keys] at u
  exact allBits (s:=.one) (w:=w) one67Reject one67Full h u

def ruled := survivors fast67Rows mid67Rows

theorem added : ruled ⊆ Sets66.filter66 ∧ ruled.card=4572 :=
  deduct fast67In mid67In fast67Count mid67Count

theorem excluded {w : Word} {z : Fin 18} (h : w ∈ ruled) : ¬Valid (machine w) 14 z := by
  rcases (show w ∈ realized .fast fast67Rows ∨ w ∈ realized .mid mid67Rows from mem_union.mp h) with p|p
  · exact Hits67.reject (w:=w) (z:=z) (R:=fast67Rows) (s:=.fast) fast67Reject p
  exact Hits67.reject (w:=w) (z:=z) (R:=mid67Rows) (s:=.mid) mid67Reject p

def filter67 := Sets66.filter66 \ ruled

theorem result : Sets66.Report filter67 14093699 4160447728 :=
  subtract (F:=fastPairNet) (T:=midPairNet) fast67Reject mid67Reject Sets66.result added

end Goldbach18.Hits67
#print axioms Goldbach18.Hits67.singleSix
#print axioms Goldbach18.Hits67.added
#print axioms Goldbach18.Hits67.excluded
#print axioms Goldbach18.Hits67.result
