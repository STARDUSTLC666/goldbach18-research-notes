import FastGK63
import FastGL63
import FastGM63
import FastKL63
import FastKM63
import FastLM63
import Join63
import Count63
/-! All six necessary conditions on fast must hold at once. -/
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 26000
namespace Goldbach18.Graph63
open Cross49 Masks61 Four62 Screen63

def fastNet : Net := ⟨fastGK,fastGL,fastGM,fastKL,fastKM,fastLM⟩

theorem fastGood {w : Word} {z : Fin 18} (h : w ∈ space (plan .fast true true))
    (v : Valid (machine w) 14 z) : Good fastNet (w 12) (w 20) (w 22) (w 24) := by
  obtain ⟨⟨g,k,l,m⟩,ne⟩ := Join63.necessary (s:=.fast) (w:=w) h v
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact gate (s:=.fast) (i:=12) (j:=20) (w:=w) (R:=fastGK)
      (A:=fastMask.g) (B:=fastMask.k) (extra:=[(59,64)]) (L:=fastGKProofs)
      fastGKChecked fastGKMask h v g k (by simpa only [List.mem_singleton] using ne)
  · exact gate (s:=.fast) (i:=12) (j:=22) (w:=w) (R:=fastGL)
      (A:=fastMask.g) (B:=fastMask.l) (extra:=[]) (L:=fastGLProofs)
      fastGLChecked fastGLMask h v g l (by simp)
  · exact gate (s:=.fast) (i:=12) (j:=24) (w:=w) (R:=fastGM)
      (A:=fastMask.g) (B:=fastMask.m) (extra:=[]) (L:=fastGMProofs)
      fastGMChecked fastGMMask h v g m (by simp)
  · exact gate (s:=.fast) (i:=20) (j:=22) (w:=w) (R:=fastKL)
      (A:=fastMask.k) (B:=fastMask.l) (extra:=[]) (L:=fastKLProofs)
      fastKLChecked fastKLMask h v k l (by simp)
  · exact gate (s:=.fast) (i:=20) (j:=24) (w:=w) (R:=fastKM)
      (A:=fastMask.k) (B:=fastMask.m) (extra:=[]) (L:=fastKMProofs)
      fastKMChecked fastKMMask h v k m (by simp)
  · exact gate (s:=.fast) (i:=22) (j:=24) (w:=w) (R:=fastLM)
      (A:=fastMask.l) (B:=fastMask.m) (extra:=[]) (L:=fastLMProofs)
      fastLMChecked fastLMMask h v l m (by simp)

theorem fastSize :
    cost fastNet fastMask.g fastMask.k fastMask.l fastMask.m=282604 := by decide +kernel

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.fastGood
#print axioms Goldbach18.Graph63.fastSize
