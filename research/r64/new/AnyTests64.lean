import AnyDrift64
import DriftTests64
/-! Even total and a visible prime pair. The termination test at the
initial input is false, yet all thirteen windows still refute validity. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 10000
namespace Goldbach18.Drift64
open Patch60 Cross49 Change62

def evenTime (n : ℕ) (d : Bool) := if d then 38 else n

theorem outside : ¬Terminates 5 3 := by
  rintro (a|b)
  · exact a 5 (by decide) (by decide) (by decide)
  contradiction

theorem auditEven :
    ∀ x ∈ trials, checkAny (model x.1) 5 3 (evenTime x.2.1 x.2.2.1)
      x.2.2.1 x.2.2.2.1 x.2.2.2.2=true := by decide +kernel

theorem compare :
    check (model (23,23,46)) 5 3 15 false 3 1=false ∧
    checkAny (model (23,23,46)) 5 3 15 false 3 1=true ∧
    checkAny (model (23,23,46)) 5 3 15 false 3 0=false ∧
    checkAny (model (23,23,46)) 5 3 15 false 0 1=false ∧
    checkAny (model (23,23,46)) 2 2 159 false 3 1=true := by decide +kernel

theorem demosEven {m : ℕ} {M : Machine m} {e : Fin 18 → Fin m} {z : Fin m}
    {t : Triple} (h : Extends (model t) M e) (u : t ∈ trials.map Prod.fst) :
    ¬Valid M (e 14) z := by
  obtain ⟨x,v,rfl⟩ := List.mem_map.mp u
  exact liftedAny (A:=model x.1) (M:=M) (e:=e) (z:=z) h (auditEven x v)

end Goldbach18.Drift64
#print axioms Goldbach18.Drift64.outside
#print axioms Goldbach18.Drift64.auditEven
#print axioms Goldbach18.Drift64.compare
#print axioms Goldbach18.Drift64.demosEven
