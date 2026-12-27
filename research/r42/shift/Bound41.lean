import Safety41
import ShiftBlank41
/-! No 18-state realization of this write-back skeleton, irrespective of
C0, u0, w0, of the start and stop labels, or of the allowed duration. -/
set_option autoImplicit false
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} {start stop : Fin k}

theorem lower (s : Shift M) (spec : Spec M start s.qO stop) : 19 ≤ k := by
  by_contra! small
  have cut : k ≤ 18 := by omega
  have alt : s.qC = s.qB ∨ (s.bj = true ∧ s.qC = s.qN) := s.known.alias_or cut
  obtain ⟨pol,merge⟩ := alt.resolve_left (s.notB spec)
  have w := (s.forcesW cut merge spec).2
  obtain ⟨a,d,x,u0,mem⟩ := s.mustReturn cut merge spec
  have hn : x ∈ [s.u,s.v,s.w] := by simpa only [
    List.mem_cons, List.not_mem_nil, or_false] using mem
  exact s.no_blank18 pol w (.inr ⟨a,d,x,u0,hn⟩)
    (show start ∈ s.roles18 from s.known.covers cut start) spec.boot

theorem excluded {T : Machine 18} (s : Shift T) (a z : Fin 18) :
    ¬Spec T a s.qO z := fun spec => (by decide : ¬19 ≤ 18) (s.lower spec)

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.lower
#print axioms Goldbach18.Mirror41.Shift.excluded
