import MidGK63
import MidGL63
import MidGM63
import MidKL63
import MidKM63
import MidLM63
import Join63
import Count63
/-! All six necessary conditions on mid must hold at once. -/
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 26000
namespace Goldbach18.Graph63
open Cross49 Masks61 Four62 Screen63

def midNet : Net := ⟨midGK,midGL,midGM,midKL,midKM,midLM⟩

theorem midGood {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (v : Valid (machine w) 14 z) : Good midNet (w 12) (w 20) (w 22) (w 24) := by
  obtain ⟨⟨g,k,l,m⟩,ne⟩ := Join63.necessary (s:=.mid) (w:=w) h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact gate (s:=.mid) (i:=12) (j:=20) (w:=w) (R:=midGK)
      (A:=midMask.g) (B:=midMask.k) (extra:=[(59,64)]) (L:=midGKProofs)
      midGKChecked midGKMask h v g k (by simpa only [List.mem_singleton] using ne)
  · exact gate (s:=.mid) (i:=12) (j:=22) (w:=w) (R:=midGL)
      (A:=midMask.g) (B:=midMask.l) (extra:=[]) (L:=midGLProofs)
      midGLChecked midGLMask h v g l (by simp)
  · exact gate (s:=.mid) (i:=12) (j:=24) (w:=w) (R:=midGM)
      (A:=midMask.g) (B:=midMask.m) (extra:=[]) (L:=midGMProofs)
      midGMChecked midGMMask h v g m (by simp)
  · exact gate (s:=.mid) (i:=20) (j:=22) (w:=w) (R:=midKL)
      (A:=midMask.k) (B:=midMask.l) (extra:=[]) (L:=midKLProofs)
      midKLChecked midKLMask h v k l (by simp)
  · exact gate (s:=.mid) (i:=20) (j:=24) (w:=w) (R:=midKM)
      (A:=midMask.k) (B:=midMask.m) (extra:=[]) (L:=midKMProofs)
      midKMChecked midKMMask h v k m (by simp)
  · exact gate (s:=.mid) (i:=22) (j:=24) (w:=w) (R:=midLM)
      (A:=midMask.l) (B:=midMask.m) (extra:=[]) (L:=midLMProofs)
      midLMChecked midLMMask h v l m (by simp)

theorem midSize :
    cost midNet midMask.g midMask.k midMask.l midMask.m=297095 := by decide +kernel

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.midGood
#print axioms Goldbach18.Graph63.midSize
