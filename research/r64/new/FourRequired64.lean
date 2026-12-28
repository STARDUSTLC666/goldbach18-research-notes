import DropGain64
import OneGMore64
import OneKMore64
/-! In the first template no three-edit solution exists, even if
the start state and the halting state can be chosen freely. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

theorem fourRequired {w : Word} {z : Fin 18} (h : w ∈ space (plan .one true true))
    (v : Valid (machine w) 14 z) :
    w 12≠59 ∧ w 20≠64 ∧ w 22≠56 ∧ w 24≠56 :=
  forceFour oneGGood oneGSize oneGCount oneGOut oneKGood oneKSize oneKCount oneKOut h v

theorem oneImpossible {w : Word} (h : w ∈ space (plan .one true true))
    (u : w 12=59 ∨ w 20=64 ∨ w 22=56 ∨ w 24=56) (a z : Fin 18) :
    ¬Spec (machine w) a 14 z := by
  intro v
  obtain ⟨g,k,l,m⟩ := fourRequired h (valid v)
  exact u.elim g fun q => q.elim k fun r => r.elim l m

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.fourRequired
#print axioms Goldbach18.Cuts64.oneImpossible
