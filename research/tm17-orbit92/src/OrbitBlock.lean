import OrbitCheckSound
import OrbitBranches
/-! A local obstruction for the 17-state blank Orbit controller. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
namespace TM17.OrbitCheck

theorem assemble {p : Plan} {d i : ℕ} (slot : ask p=3+i)
    (toward : ∀ b r, closed d (fill p i (b,r,4))=true)
    (rest : (answers.filter (fun u => u.2.2!=4)).all
      (fun u => closed d (fill p i u))=true) :
    closed (d+1) p=true := by
  rw [closed,slot,ite_eq_right (by omega : 3+i≠0),ite_eq_right (by omega : ¬3+i<3),
      Nat.add_sub_cancel_left]
  apply List.all_eq_true.mpr
  rintro ⟨b,r,s⟩ hm
  by_cases h : s=4
  · subst s
    exact toward b r
  · exact List.all_eq_true.mp rest (b,r,s) (List.mem_filter.mpr ⟨hm, by simpa⟩)

theorem certificate : closed 3 core=true := by
  apply assemble (i:=7) (by decide +kernel)
  · intro b r
    cases b <;> cases r
    · exact branch0
    · exact branch1
    · exact branch2
    · exact branch3
  · decide +kernel

theorem noThree {m : Machine 17} (e : LocalEdit m) : ¬ Handles m :=
  fun h => disprove h (extend e) certificate

end TM17.OrbitCheck
#print axioms TM17.OrbitCheck.noThree
