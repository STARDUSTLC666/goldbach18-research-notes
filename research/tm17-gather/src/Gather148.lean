import GatherOrbit
import Mathlib.Tactic.IntervalCases
/-! The former right rejection and left loop, now on a complete row. -/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2700000
namespace TM17.Gather

theorem first148 : First 148 137 11 := by
  refine ⟨⟨by decide,by decide,rfl⟩,?_⟩
  rintro a b ⟨pa,pb,sum⟩
  by_contra! gt
  have lo := pb.two_le
  have hi : b≤10 := by omega
  have both : (148-b).Prime ∧ b.Prime := by
    rw [show 148-b=a by omega]
    exact ⟨pa,pb⟩
  clear pa pb sum gt
  interval_cases b <;> revert both <;> decide

theorem row148 (o : Slot) (l r : Bits) :
    let v := zero 8 r
    Run (table o) (row 148 l r) (entry 139 9 l v) ∧
    Go (table o) (rightTime 139 9) (entry 139 9 l v) (entry 138 10 l v) ∧
    Go (table o) (leftTime 138) (entry 138 10 l v) (entry 137 11 l v) ∧
    Run1 (table o) (entry 137 11 l v) (outlet 137 11 l r) := by
  let v := zero 8 r
  refine ⟨?_,rightReturn o l v (by decide : Nat.Prime 139) (by decide : 2≤9)
    (by decide) (by decide),leftReturn o l v (by decide : 2≤138) (by decide) 10,
    primeOutlet o l r (by decide : Nat.Prime 137) (by decide : Nat.Prime 11) (by decide)⟩
  exact arrive o l v (by decide : 1≤139) (by decide : 139≤145) (by decide : 3≤3)
      (by decide : 8≤148) (by decide) rfl (fun c d f g _ => by
        have := first148.2 c d f;omega)

end TM17.Gather
#print axioms TM17.Gather.first148
#print axioms TM17.Gather.row148
