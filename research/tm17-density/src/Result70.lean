import WheelRun70
import Periodic70
/-! The genuinely correct stages of either mod-six machine are infinite
and have upper Banach density zero. Every prescribed length of consecutive
failures occurs on an explicit progression of starting indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TM17.Wheel
open TM17.Uniform

theorem sparseGood (v : Bool) : Sparse (fun n => ¬ BadStage v n) :=
  (boundedSparse 5).mono (fun n good => (stageAlternative v n).resolve_left good)

theorem streak (v : Bool) (L t j : ℕ) (hj : j<L) :
    BadStage v (offset 5 L t + j) :=
  (stageAlternative v _).resolve_right (TM17.Uniform.gap 5 L t j hj)

theorem result (v : Bool) :
    (∀ N, ∃ n>N, ¬BadStage v n) ∧ Sparse (fun n => ¬BadStage v n) ∧
      ∀ L t j, j<L → BadStage v (offset 5 L t + j) :=
  ⟨unboundedCorrect v,sparseGood v,streak v⟩

end TM17.Wheel
#print axioms TM17.Wheel.sparseGood
#print axioms TM17.Wheel.streak
#print axioms TM17.Wheel.result
