import All98
import Sound98

/-! A true halt cannot be introduced by deleting any number of slots
and changing one further action while preserving eleven local returns.
The starting control and the path from a blank tape are not constrained. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM17.Gate98
open Bound16

def Sparse (m : Machine 16) :=
  ∃ d : Fin 32, ∀ s b, slot s b ≠ d →
    act m s b = none ∨ act m s b = act quotient16 s b

theorem encoded : ∀ u : Move 16, ∃ a : Fin 64, decode a=u := by
  rintro ⟨w,d,q⟩
  revert w d q
  decide +kernel

theorem relaxed {m : Machine 16} (h : Sparse m) :
    ∃ d a, Sub m (patched d a) := by
  obtain ⟨d,g⟩ := h
  let k : Fin 16 := ⟨d.val/2,by omega⟩
  let c := d.val%2 == 1
  obtain ⟨a,ha⟩ := encoded ((act m k c).getD (false,false,0))
  refine ⟨d,a,?_⟩
  intro i b u e
  by_cases f : slot i b = d
  · have q : k=i ∧ c=b := by
      subst d
      exact slotInverse i b
    rw [q.1,q.2,e] at ha
    cases b <;> simp [act,patched,edit,f,ha]
  · have v := (g i b f).resolve_left (by rw [e];simp)
    have eq := v.symm.trans e
    cases b <;> simp [act,patched,edit,f] <;> exact eq

theorem rigid {m : Machine 16} (h : Sparse m) (f : Fits m) :
    ∃ g, Sub m (special g) := by
  obtain ⟨d,a,z⟩ := relaxed h
  have c := checked d a
  rw [check,passes z f] at c
  simp only [Bool.not_true,Bool.or_false,exception,decide_eq_true_eq] at c
  rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | eq
  · exact ⟨1,z⟩
  · exact ⟨2,z⟩
  · rw [restore eq] at z
    exact ⟨0,z⟩

theorem noMissing {m : Machine 16} (h : Sparse m) (f : Fits m) : ¬Missing m := by
  obtain ⟨g,z⟩ := rigid h f
  exact fun hole => gap z hole f

theorem classify {m : Machine 16} (h : Sparse m) (f : Fits m) :
    ∃ g, m=special g := by
  obtain ⟨g,z⟩ := rigid h f
  have eq (i : Fin 16) (b : Bool) : act m i b = act (special g) i b := by
    cases r : act m i b with
    | none => exact False.elim (noMissing h f ⟨i,b,r⟩)
    | some u => exact (z _ _ _ r).symm
  exact ⟨g,funext fun i => Prod.ext (eq i false) (eq i true)⟩

theorem nonhalting {m : Machine 16} (h : Sparse m) (f : Fits m) (s : Fin 16) (t : ℕ) :
    ¬haltAt m (blank s) t := fun ht => noMissing h f (hasHole ht)

end TM17.Gate98
#print axioms TM17.Gate98.classify
#print axioms TM17.Gate98.nonhalting
