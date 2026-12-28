import Probe56
import KitBuild56
/-! Realize all three alternatives on 18 states, changing only N1. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug}
abbrev model (s : Fin 7) := Kit.rows s keep

theorem eight (s : Fin 7) (code : s=2 ∨ s=4 ∨ s=6) :
    Routed (model s) ∧ Nine (model s) ∧
    run (board (model s)) (blank 5) 32=some (pair 14 2 2) := by
  refine ⟨?_,?_,Kit.origin s keep rfl⟩
  · rcases code with rfl|rfl|rfl <;> unfold Routed <;> decide +kernel
  intro q h u
  rw [(Kit.realize s keep).test.exact h]
  rcases code with rfl|rfl|rfl <;> interval_cases q <;> unfold Reader.language <;> decide +kernel

theorem three_tables : Test (model 2) A ∧ Test (model 4) B ∧ Test (model 6) F := by
  refine ⟨change_test (Kit.realize 2 keep).test (firstA _ ?_ rfl),
    change_test (Kit.realize 4 keep).test (firstB _ ?_ rfl),
    change_test (Kit.realize 6 keep).test (firstF _ ?_ rfl)⟩
  · exact (eight _ (.inl rfl)).2.1
  · exact (eight _ (.inr (.inl rfl))).2.1
  exact (eight _ (.inr (.inr rfl))).2.1

theorem separate : Stop16 (model 2) ∧ Escape (model 4) ∧ Stop16 (model 6) :=
  ⟨terminal_A three_tables.1,injective_B three_tables.2.1,terminal_F three_tables.2.2⟩

theorem one_bit (s t : Fin 7) (i : Fin 18) (x : Bool) (h : i≠13 ∨ x=false) :
    act (board (model s)) i x=act (board (model t)) i x := by
  fin_cases i <;> cases x <;> first | rfl | (exfalso; exact (by decide : ¬(13 ≠ (13 : Fin 18) ∨ true=false)) h)

theorem same_finite : board (model 6) = finite := by
  funext i
  fin_cases i <;> rfl

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.eight
#print axioms Goldbach18.Port56Tail.three_tables
#print axioms Goldbach18.Port56Tail.separate
#print axioms Goldbach18.Port56Tail.one_bit
#print axioms Goldbach18.Port56Tail.same_finite
