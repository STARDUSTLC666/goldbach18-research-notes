import Coupled62
/-! Keep the correlations of G0, K0, L0 and M0 in one finite set.
R0 still has one choice at the original base and 73 at each other base. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
namespace Goldbach18.Join63
open Finset Cross49 Masks61 Four62

abbrev Quad := Digit × Digit × Digit × Digit

def proj (w : Word) : Quad := (w 12,w 20,w 22,w 24)

def mask : Start → Allow
  | .one => oneMask
  | .fast => fastMask
  | .mid => midMask

theorem necessary {s : Start} {w : Word} {z : Fin 18}
    (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z) :
    Pass (mask s) w ∧ (w 12,w 20) ≠ (59,64) := by
  refine ⟨?_,?_⟩
  · cases s with
    | one =>
      rw [mask,←oneExact]
      exact passes (s:=.one) (w:=w) (t:=oneTests) h v oneCheck
    | fast =>
      rw [mask,←fastExact]
      exact passes (s:=.fast) (w:=w) (t:=fastTests) h v fastCheck
    | mid =>
      rw [mask,←midExact]
      exact passes (s:=.mid) (w:=w) (t:=midTests) h v midCheck
  intro e
  obtain ⟨g,k⟩ := Prod.mk.inj e
  exact (three (s:=s) (w:=w) h v).2.2.elim (fun n => n g) (fun n => n k)

def packed (w : Word) : Digit × Quad := (w 34,proj w)

theorem slice (T : Finset Word) (s : Start) (U : Finset Quad)
    (a : ∀ w ∈ T, w ∈ space (plan s true true) → proj w ∈ U) :
    (T ∩ space (plan s true true)).card ≤ weight s * U.card := by
  have sub : (T ∩ space (plan s true true)).image packed ⊆
      options (plan s true true) 34 ×ˢ U := by
    intro u hu
    obtain ⟨w,m,rfl⟩ := mem_image.mp hu
    obtain ⟨t,p⟩ := mem_inter.mp m
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp p 34,a w t p⟩
  have cnt := card_le_card sub
  rw [card_product,weight_eq,card_image_of_injOn] at cnt
  · exact cnt
  intro w hw v hv g
  apply Four62.inject (s:=s) (mem_inter.mp hw).2 (mem_inter.mp hv).2
  exact congrArg (fun u : Digit × Quad =>
    (u.1,(((u.2.1,u.2.2.1),u.2.2.2.1),u.2.2.2.2))) g

theorem joint (T : Finset Word) (U V W : Finset Quad) (h : T ⊆ Four62.«universe»)
    (a : ∀ w ∈ T, w ∈ space (plan .one true true) → proj w ∈ U)
    (b : ∀ w ∈ T, w ∈ space (plan .fast true true) → proj w ∈ V)
    (c : ∀ w ∈ T, w ∈ space (plan .mid true true) → proj w ∈ W) :
    T.card ≤ U.card + 73 * V.card + 73 * W.card := by
  have d (s t : Start) (n : s ≠ t) :
      Disjoint (T ∩ space (plan s true true)) (T ∩ space (plan t true true)) :=
    (Four62.apart n).mono inter_subset_right inter_subset_right
  have one := slice T .one U a
  rw [show weight .one=1 by rfl,one_mul] at one
  conv_lhs => rw [←inter_eq_left.mpr h]
  rw [Four62.«universe»,inter_union_distrib_left,inter_union_distrib_left,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨d .one .mid (by decide),d .fast .mid (by decide)⟩),
    card_union_of_disjoint (d .one .fast (by decide))]
  exact Nat.add_le_add (Nat.add_le_add one (slice T .fast V b)) (slice T .mid W c)

end Goldbach18.Join63
#print axioms Goldbach18.Join63.necessary
#print axioms Goldbach18.Join63.slice
#print axioms Goldbach18.Join63.joint
