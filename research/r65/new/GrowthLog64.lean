import Grow64
set_option autoImplicit false
namespace Goldbach18.Grow64
open Cross49 Masks61 RMask64

def test (s : Start) (D : List Proof) := D.all (verify s)
def bits (D : List Proof) (t : RMask64.Row) := D.foldr (fun d m => mask d.cube t ||| m) 0

theorem conflict {s : Start} {D : List Proof} {w : Word} {z : Fin 18}
    (ok : test s D=true) (h : w ∈ space (plan s true true))
    (hit : (bits D (row w)).testBit (w 34).val=true) : ¬Valid (machine w) 14 z := by
  induction D with
  | nil =>
    change Nat.testBit 0 _=true at hit
    rw [Nat.zero_testBit] at hit
    contradiction
  | cons d D ih =>
    change (verify s d && test s D)=true at ok
    change (mask d.cube (row w) ||| bits D (row w)).testBit _=true at hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact hit.elim (sound (d:=d) (s:=s) (w:=w) (z:=z) a h) (ih b)

end Goldbach18.Grow64
#print axioms Goldbach18.Grow64.conflict
