import CutReset
import CutBlocks
import CutGoal
/-! Concrete necessary restart distances for the sufficient interface.
No assumptions on the internal representation or duration of one update. -/
set_option autoImplicit false
namespace TM17.Cut.Jump
variable {k : ℕ} {C : Layout k} {m : Machine k} {s : Fin k}

theorem limits (L : Local m C) (A : Start m C s 6) :
    Required m C s 6 1 3 ∧ Required m C s 6 3 46 ∧
    Required m C s 6 5 151 ∧ Required m C s 6 9 275 ∧
    Required m C s 6 11 478 ∧ Required m C s 6 13 913 :=
  ⟨required L A block1,required L A block3,required L A block5,
    required L A block9,required L A block11,required L A block13⟩

theorem goalAndLimits {C : Layout 17} {m : Machine 17} {s : Fin 17}
    (L : Local m C) (A : Start m C s 6) :
    Phase.PublicGoal ∧ Required m C s 6 13 913 :=
  ⟨sufficient L A,required L A block13⟩

end TM17.Cut.Jump
#print axioms TM17.Cut.Jump.limits
#print axioms TM17.Cut.Jump.goalAndLimits
