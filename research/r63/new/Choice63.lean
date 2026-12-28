import JoinExact63
import ExactGraph63
/-! The graph filter is necessary for the machine rules. Its survivor
count is the size of the filter, not the number of valid machines. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500
namespace Goldbach18.Graph63
open Cross49 Masks61 Four62 Finset

def pack (A : Net) (B : Allow) :=
  (picks A B.g B.k B.l B.m).toFinset

lemma belongs {s : Start} {w : Word} {z : Fin 18} {A : Net}
    (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z)
    (g : Good A (w 12) (w 20) (w 22) (w 24)) :
    w ∈ Join63.accepted s (pack A (Join63.mask s)) := by
  obtain ⟨⟨p,q,r,y⟩,_⟩ := Join63.necessary (s:=s) (w:=w) h v
  refine mem_filter.mpr ⟨h,List.mem_toFinset.mpr ?_⟩
  exact contains A _ _ _ _ ⟨p,q,r,y,g⟩

lemma count (A : Net) (s : Start) :
    let B := Join63.mask s
    (pack A B).card=cost A B.g B.k B.l B.m := by
  have q : (Join63.mask s).g.Nodup ∧ (Join63.mask s).k.Nodup ∧
      (Join63.mask s).l.Nodup ∧ (Join63.mask s).m.Nodup := by
    cases s <;> decide +kernel
  exact exactCount A _ _ _ _ q.1 q.2.1 q.2.2.1 q.2.2.2

lemma subset (U V W : Finset Quad) :
    Join63.selected U V W ⊆ Four62.«universe» := by
  exact union_subset_union
    (union_subset_union (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.belongs
#print axioms Goldbach18.Graph63.count
#print axioms Goldbach18.Graph63.subset
