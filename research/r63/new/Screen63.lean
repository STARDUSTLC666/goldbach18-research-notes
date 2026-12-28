import Coupled62
/-! A trace certificate for two specified read entries rules out every
completion of the other free entries with the specified values. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Goldbach18.Screen63
open Cross49 Patch60 Masks61 Change62

def pairPlan (s : Start) (i j : Slot) (a b : Digit) : Plan := fun k =>
  if k=i then some a else if k=j then some b else plan s true true k

def audit (s : Start) (i j : Slot) (L : List ((Digit × Digit) × Cert)) : Bool :=
  L.all fun y => verify (pairPlan s i j y.1.1 y.1.2) y.2

theorem specialize {w : Word} {s : Start} (h : w ∈ space (plan s true true))
    (i j : Slot) : w ∈ space (pairPlan s i j (w i) (w j)) := by
  apply Fintype.mem_piFinset.mpr
  intro k
  by_cases hi : k=i
  · subst k
    simp [pairPlan,options]
  by_cases hj : k=j
  · subst k
    simp [pairPlan,options,hi]
  have h' := Fintype.mem_piFinset.mp h k
  simpa only [options,pairPlan,ite_eq_right hi,ite_eq_right hj] using h'

theorem «clear» {w : Word} {s : Start} {z : Fin 18} {i j : Slot}
    {L : List ((Digit × Digit) × Cert)} (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) (ok : audit s i j L=true) :
    (w i,w j) ∉ L.map Prod.fst := by
  intro m
  obtain ⟨⟨p,c⟩,u,e⟩ := List.mem_map.mp m
  change p=(w i,w j) at e
  subst p
  exact sound (specialize h i j) c (List.all_eq_true.mp ok _ u) v

end Goldbach18.Screen63
#print axioms Goldbach18.Screen63.specialize
#print axioms Goldbach18.Screen63.clear
