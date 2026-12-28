import PatchCore60
/-! A stronger necessary condition on the original 25 entries.
Each old return L0 or M0 by itself is fatal, regardless of G0,K0. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Goldbach18.Change62
open Cross49 Patch60
variable {k : ℕ} {M : Machine k} {e : Fin 17 → Fin k} {z : Fin k}

theorem five :
    check (part 22 24) 14 14 (.meet 5 25 192 30 2 0)=true := by decide +kernel

theorem seven :
    check (part 22 22) 14 14 (.meet 7 91 600 98 2 0)=true := by decide +kernel

theorem hundred :
    check (part 24 24) 14 14 (.meet 5 119 756 124 2 0)=true := by decide +kernel

theorem both (v : Valid M (e 14) z) (h : Keep M e) :
    ¬Same M e 22 ∧ ¬Same M e 24 :=
  ⟨fun a => (extendsPart h a a).excluded seven v,
    fun a => (extendsPart h a a).excluded hundred v⟩
end Goldbach18.Change62
#print axioms Goldbach18.Change62.five
#print axioms Goldbach18.Change62.seven
#print axioms Goldbach18.Change62.hundred
#print axioms Goldbach18.Change62.both
