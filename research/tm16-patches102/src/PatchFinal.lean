import PatchStarts
import PatchSieve
/-! The site clock condition itself excludes these two machines. -/
set_option autoImplicit false
namespace QuickStream.Patch
open ZeroStart QuickStream.Deletion
def Bounded (p : R) (q : Fin 16) :=
  ∀ t, Stops (step (packaged p)) (frame (seed q)) t → ∃ n, BadEven n ∧ n ≤ 2*t+4

theorem invalid {p : R} {q : Fin 16} {t : ℕ}
    (h : Stops (step (packaged p)) (frame (seed q)) t) (le : t ≤ 688) :
    ¬ Bounded p q := by
  intro bound
  obtain ⟨n,b,lim⟩ := bound t h
  have := QuickStream.Patch.lower b
  omega

theorem both : ¬ Bounded one 0 ∧ ¬ Bounded two 3 :=
  ⟨invalid first (by decide),invalid second (by decide)⟩

theorem otherStarts : ¬ Bounded one 2 ∧ ¬ Bounded one 3 ∧ ¬ Bounded one 12 :=
  ⟨invalid fromC (by decide),invalid fromD (by decide),invalid fromM (by decide)⟩

end QuickStream.Patch
#print axioms QuickStream.Patch.both
#print axioms QuickStream.Patch.otherStarts
