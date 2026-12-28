import OneGK63
import OneGL63
import OneGM63
import OneKL63
import OneKM63
import OneLM63
import Join63
import Count63
/-! All six necessary conditions on one must hold at once. -/
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 26000
namespace Goldbach18.Graph63
open Cross49 Masks61 Four62 Screen63

def oneNet : Net := ⟨oneGK,oneGL,oneGM,oneKL,oneKM,oneLM⟩

theorem oneGood {w : Word} {z : Fin 18} (h : w ∈ space (plan .one true true))
    (v : Valid (machine w) 14 z) : Good oneNet (w 12) (w 20) (w 22) (w 24) := by
  obtain ⟨⟨g,k,l,m⟩,ne⟩ := Join63.necessary (s:=.one) (w:=w) h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact gate (s:=.one) (i:=12) (j:=20) (w:=w) (R:=oneGK)
      (A:=oneMask.g) (B:=oneMask.k) (extra:=[(59,64)]) (L:=oneGKProofs)
      oneGKChecked oneGKMask h v g k (by simpa only [List.mem_singleton] using ne)
  · exact gate (s:=.one) (i:=12) (j:=22) (w:=w) (R:=oneGL)
      (A:=oneMask.g) (B:=oneMask.l) (extra:=[]) (L:=oneGLProofs)
      oneGLChecked oneGLMask h v g l (by simp)
  · exact gate (s:=.one) (i:=12) (j:=24) (w:=w) (R:=oneGM)
      (A:=oneMask.g) (B:=oneMask.m) (extra:=[]) (L:=oneGMProofs)
      oneGMChecked oneGMMask h v g m (by simp)
  · exact gate (s:=.one) (i:=20) (j:=22) (w:=w) (R:=oneKL)
      (A:=oneMask.k) (B:=oneMask.l) (extra:=[]) (L:=oneKLProofs)
      oneKLChecked oneKLMask h v k l (by simp)
  · exact gate (s:=.one) (i:=20) (j:=24) (w:=w) (R:=oneKM)
      (A:=oneMask.k) (B:=oneMask.m) (extra:=[]) (L:=oneKMProofs)
      oneKMChecked oneKMMask h v k m (by simp)
  · exact gate (s:=.one) (i:=22) (j:=24) (w:=w) (R:=oneLM)
      (A:=oneMask.l) (B:=oneMask.m) (extra:=[]) (L:=oneLMProofs)
      oneLMChecked oneLMMask h v l m (by simp)

theorem oneSize :
    cost oneNet oneMask.g oneMask.k oneMask.l oneMask.m=156078 := by decide +kernel

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.oneGood
#print axioms Goldbach18.Graph63.oneSize
