import Pump62
import Factor62
/-! Registering exactly the remaining combinations of the three actions. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
namespace Goldbach18.Change62
open Cross49 Patch60 Masks61
variable {w : Word} {s : Start} {z : Fin 18}

def rows (s : Start) (D : List Duo) :=
  (D.filter fun x => decide (x.1 ≠ 45)).flatMap fun x =>
    ((List.finRange 73).filter fun r => allowed s x.1 x.2 r).map fun r => (x.1,x.2,r)

def others (s : Start) (D : List Duo) (E : List (Triple × Cert)) :=
  (rows s D).filter fun t => decide (t ∉ E.map Prod.fst)

def audit (s : Start) (E : List (Triple × Cert)) :=
  E.all fun y => verify (sealedPlan s y.1) y.2

theorem remain {D : List Duo} {E : List (Triple × Cert)}
    (ok : audit s E=true) (h : w ∈ space (plan s false true))
    (v : Valid (machine w) 14 z) (a : w 22≠45) (m : (w 22,w 24) ∈ D) :
    key w ∈ others s D E := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨(w 22,w 24),List.mem_filter.mpr ⟨m,decide_eq_true a⟩,?_⟩
    exact List.mem_map.mpr ⟨w 34,List.mem_filter.mpr ⟨List.mem_finRange _,allow h v⟩,rfl⟩
  apply decide_eq_true
  intro d
  obtain ⟨⟨t,c⟩,ec,on⟩ := List.mem_map.mp d
  change t=key w at on
  subst t
  unfold audit at ok
  exact sound (P:=sealedPlan s (key w)) (sealedSpace (s:=s) (w:=w) h) c
    (List.all_eq_true.mp ok (key w,c) ec) v

end Goldbach18.Change62
#print axioms Goldbach18.Change62.remain
