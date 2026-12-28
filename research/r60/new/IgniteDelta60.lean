import IgniteOne60
/-! An exact one-entry repair in the original numbering. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.OneRepair60
open Ignite60

theorem onlyB0 (i : Fin 17) (b : Bool) :
    act tm i.castSucc b ≠ (act Compact60.tm i b).map (liftMove Fin.castSucc) ↔
      i=1 ∧ b=false := by
  fin_cases i <;> cases b <;> decide

theorem zeroFails (M : Machine 18) (h : unchanged M Fin.castSucc) (s : Fin 18) :
    ¬reaches M (blank s) (pair 14 2 2) := by
  apply appendFails h (fun _ _ h => Fin.ext (congrArg (fun q : Fin 18 => q.val) h)) 17 _ _ s
  · intro i
    have : i.val<17 := i.isLt
    intro u
    have a := congrArg Fin.val u
    change i.val=17 at a
    omega
  intro q
  by_cases u : q.val<17
  · exact .inr ⟨⟨q.val,u⟩,Fin.ext rfl⟩
  left
  apply Fin.ext
  change q.val=17
  omega
end Goldbach18.OneRepair60
#print axioms Goldbach18.OneRepair60.onlyB0
#print axioms Goldbach18.OneRepair60.zeroFails
