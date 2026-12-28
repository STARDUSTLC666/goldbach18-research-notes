import RMask64
/-! A batch of sparse counterexamples. Both keys are optional routing
hints. The semantic checks always use the entries of each record. -/
set_option autoImplicit false
namespace Goldbach18.Sets66
open Masks61 RMask64
abbrev Group := Option Digit × Option Digit × Log
abbrev Batch := List Group

def safe (s : Start) (D : Batch) := D.all (fun t => audit s t.2.2)

lemma plus {s : Start} {D T : Batch} (a : safe s D=true) (b : safe s T=true) :
    safe s (D++T)=true := by
  simpa only [safe,List.all_append,Bool.and_eq_true] using And.intro a b

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.plus
