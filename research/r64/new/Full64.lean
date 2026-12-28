import Cuts64
/-! Any two remaining entries can be pinned as well, producing a
certificate for a whole quadruple, uniformly in R0 when it is free. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Goldbach18.Cuts64
open Cross49 Patch60 Masks61

abbrev Four := Digit × Digit × Digit × Digit
abbrev Log := List (Four × Trace)
def full (s : Start) (x : Four) : Plan :=
  pin (pin (Screen63.pairPlan s 12 20 x.1 x.2.1) (some (22,x.2.2.1))) (some (24,x.2.2.2))

def tests (s : Start) (L : Log) := L.all fun x => check (full s x.1) x.2

theorem append {s : Start} {L K : Log} (a : tests s L=true) (b : tests s K=true) :
    tests s (L++K)=true := by
  simpa only [tests,List.all_append,Bool.and_eq_true] using And.intro a b

theorem validExclusion {s : Start} {L : Log} (t : tests s L=true)
    {w : Word} {z : Fin 18} (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) : (w 12,w 20,w 22,w 24) ∉ L.map Prod.fst := by
  intro m
  obtain ⟨⟨ab,d⟩,hd,e⟩ := List.mem_map.mp m
  change ab=(w 12,w 20,w 22,w 24) at e
  subst ab
  have g : w ∈ space (full s (w 12,w 20,w 22,w 24)) :=
    addPin (c:=some (24,w 24))
      (addPin (c:=some (22,w 22)) (Screen63.specialize h 12 20) rfl) rfl
  exact sound g d (List.all_eq_true.mp t _ hd) v

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.append
#print axioms Goldbach18.Cuts64.validExclusion
