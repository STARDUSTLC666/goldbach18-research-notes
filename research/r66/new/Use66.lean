import Packs66
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Goldbach18.Sets66
open Cross49 Masks61 RMask64
def tags (e : Sets66.Group) (x : Cube) := decide (x.g=e.1 ∧ x.k=e.2.1 ∧ x.r=none)
def marks (e : Sets66.Group) := bitsOf e.2.2 fun u => if tags e u.1 then band u.1.l u.1.m else 0
def keepG (D : Batch) (g : Digit) := D.filter (fun e => accepts e.1 g)
def marksK (L : Batch) (k : Digit) := bitsOf L fun e => if accepts e.2.1 k then marks e else 0
theorem backed {s : Start} {w : Word} {z : Fin 18} {D : Batch}
    (a : safe s D=true) (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z) :
    (marksK (keepG D (w 12)) (w 20)).testBit (pos (w 22) (w 24))=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  unfold marksK at b
  obtain ⟨e,he,d⟩ := hit.mp b
  obtain ⟨u,pg⟩ := List.mem_filter.mp he
  have he' : audit s e.2.2=true := List.all_eq_true.mp a _ u
  split at d
  case isFalse => simp at d
  next pk =>
    unfold marks at d
    obtain ⟨r,m,i⟩ := hit.mp d
    split at i
    case isFalse => simp at i
    next q =>
      unfold tags at q
      obtain ⟨g,k,t⟩ := of_decide_eq_true q
      obtain ⟨l,n⟩ := matchBand i
      have eq := RMask64.single (s:=s) (w:=w) (d:=r) (List.all_eq_true.mp he' _ m) h v
      rw [RMask64.mask,row,g,k,t,pg,pk,l,n] at eq
      have b : (column none).testBit (w 34).val=false := eq
      rw [atColumn] at b
      contradiction
end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.backed
