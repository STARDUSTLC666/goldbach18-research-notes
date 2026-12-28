import Circuit66
import Triple66
import Zig66
/-! Single interface for the six exclusions that ignore G0. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
namespace Goldbach18.MidSix66
open Cross49 Masks61

def patterns : List (Digit × Digit × Digit × Digit) :=
  [(43,44,23,45),(47,44,23,45),(52,23,43,41),(52,23,51,41),(52,23,51,29),(52,41,23,43)]

theorem exclude {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (a : (w 20,w 22,w 24,w 34) ∈ patterns) : ¬Valid (machine w) 14 z := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at a
  rcases a with ⟨k,l,m,r⟩|⟨k,l,m,r⟩|⟨k,l,m,r⟩|⟨k,l,m,r⟩|⟨k,l,m,r⟩|⟨k,l,m,r⟩
  · exact Circuit66.exclude (w:=w) (z:=z) h (.inl ⟨.inl k,l,m,r⟩)
  · exact Circuit66.exclude (w:=w) (z:=z) h (.inl ⟨.inr k,l,m,r⟩)
  · exact Circuit66.exclude (w:=w) (z:=z) h (.inr ⟨k,l,.inl m,r⟩)
  · exact Circuit66.exclude (w:=w) (z:=z) h (.inr ⟨k,l,.inr m,r⟩)
  · exact Triple66.exclude (w:=w) (z:=z) h k l m (.inl r)
  exact Zig66.exclude (w:=w) (z:=z) h k l m r

end Goldbach18.MidSix66
#print axioms Goldbach18.MidSix66.exclude
