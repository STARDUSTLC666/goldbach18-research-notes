import Task16
/-! Every single instruction is used by time 189, inclusive. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 9000
namespace TM17.Local16
open Bound16

def whenRead (i : Fin 16) (a : Bool) :=
  (10876855771879294733433488872124861496341561004441619486506126844031855500032 >>> (8*(2*i.val + if a then 1 else 0))) % 256

def verifies (i : Fin 16) (a : Bool) :=
  let t := whenRead i a
  decide (t < 190) && match iterate quotient16 (vacant 0) t with
  | none => false
  | some v => v.s == i && v.here == a

theorem checked : ∀ i a, verifies i a = true := by decide +kernel

theorem visited (i : Fin 16) (a : Bool) :
    ∃ t, t < 190 ∧ ∃ c, run quotient16 (blank 0) t=some c ∧ c.1=i ∧ c.2 0=a := by
  have h := checked i a
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,h⟩ := h
  refine ⟨whenRead i a,l,?_⟩
  cases e : iterate quotient16 (vacant 0) (whenRead i a) with
  | none => rw [e] at h;contradiction
  | some v =>
    rw [e] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have r := iterate_sound e
    rw [view_vacant] at r
    exact ⟨_,r,h.1,h.2⟩

end TM17.Local16
#print axioms TM17.Local16.visited
