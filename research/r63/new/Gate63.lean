import Screen63
import Net63
/-! A permitted pair must be an edge unless one of the exclusions
is violated. Only the necessary direction is used. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Graph63
open Cross49 Patch60 Masks61 Screen63
variable {s : Start} {i j : Slot} {w : Word} {z : Fin 18}
  {A B : List Digit} {R : Digit → ℕ} {extra : List (Digit × Digit)}
  {L T : List ((Digit × Digit) × Cert)}

lemma appendOK (h : audit s i j L=true) (m : audit s i j T=true) :
    audit s i j (L++T)=true := by
  simpa only [audit,List.all_append,Bool.and_eq_true] using And.intro h m

def compatible (R : Digit → ℕ) (A B : List Digit) (D : List (Digit × Digit)) : Bool :=
  A.all fun a =>
    let bad := (D.filter fun e => decide (e.1=a)).map Prod.snd
    B.all fun b => (R a).testBit b.val || decide (b∈bad)

theorem gate (t : audit s i j L=true)
    (g : compatible R A B (extra ++ L.map Prod.fst)=true)
    (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z)
    (x : w i ∈ A) (y : w j ∈ B) (d : (w i,w j) ∉ extra) :
    (R (w i)).testBit (w j).val=true := by
  unfold compatible at g
  have q := List.all_eq_true.mp (List.all_eq_true.mp g _ x) _ y
  rcases Bool.or_eq_true_iff.mp q with r|r
  · exact r
  obtain ⟨⟨a,b⟩,e,m⟩ := List.mem_map.mp (of_decide_eq_true r)
  obtain ⟨u,p⟩ := List.mem_filter.mp e
  have eq : a=w i := of_decide_eq_true p
  change b=w j at m
  subst a b
  exact False.elim (Screen63.clear (i:=i) (j:=j) (s:=s) (w:=w) (L:=L) h v t
    ((List.mem_append.mp u).resolve_left d))

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.appendOK
#print axioms Goldbach18.Graph63.gate
