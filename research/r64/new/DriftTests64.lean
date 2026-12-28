import Drift64
import Pump62
/-! A regression test from R62. A single checker now covers these
thirteen machines without a separate induction for each return rule. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9000
namespace Goldbach18.Drift64
open Patch60 Cross49 Change62

def trials : List (Triple × ℕ × Bool × ℕ × ℕ) :=
  [((23,23,32),16,false,5,0),((23,23,46),15,false,3,1),
   ((23,23,50),15,false,3,1),((23,43,32),18,false,5,0),
   ((23,43,46),17,false,3,1),((23,43,50),17,false,5,1),
   ((23,45,32),12,false,5,0),((23,45,46),13,false,3,1),
   ((47,23,32),16,false,7,0),((47,23,46),15,false,5,1),
   ((47,23,48),33,true,1,0),((47,23,50),15,false,3,1),
   ((58,23,50),15,false,3,1)]

theorem audit :
    ∀ x ∈ trials, check (model x.1) 5 2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2=true := by
  decide +kernel

theorem demos {m : ℕ} {M : Machine m} {e : Fin 18 → Fin m} {z : Fin m}
    {t : Triple} (h : Extends (model t) M e) (u : t ∈ trials.map Prod.fst) :
    ¬Valid M (e 14) z := by
  obtain ⟨x,v,rfl⟩ := List.mem_map.mp u
  exact lifted (A:=model x.1) (M:=M) (e:=e) (z:=z) h (audit x v)

theorem controls :
    check (model (23,23,46)) 5 2 15 false 3 0=false ∧
    check (model (23,23,46)) 5 2 15 true 3 1=false ∧
    check (model (23,23,46)) 5 2 15 false 0 1=false ∧
    check (model (47,23,48)) 5 2 33 false 1 0=false := by decide +kernel

end Goldbach18.Drift64
#print axioms Goldbach18.Drift64.audit
#print axioms Goldbach18.Drift64.demos
#print axioms Goldbach18.Drift64.controls
