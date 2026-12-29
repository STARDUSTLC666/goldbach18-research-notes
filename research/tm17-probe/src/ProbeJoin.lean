import ProbeUpper
/-! Split kernel evaluation into disjoint cases without granting the
case list any special status. The complementary list is checked too. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Probe
variable {d i : ℕ} {p : Program}

theorem branch (l : List ℕ) (slot : issue p = 3+i)
    (rest : ((List.range 40).filter fun a => !(l.contains a)).all
      (fun a => closed d (put p i a))=true)
    (checks : ∀ a ∈ l, closed d (put p i a)=true) :
    closed (d+1) p=true := by
  rw [closed,slot,ite_eq_right (by omega : 3+i≠0),ite_eq_right (by omega : ¬3+i<3)]
  rw [Nat.add_sub_cancel_left,List.all_eq_true]
  intro a ha
  by_cases h : a∈l
  · exact checks a h
  · exact List.all_eq_true.mp rest a (List.mem_filter.mpr ⟨ha,by simp [h]⟩)

theorem lower (cert : closed 5 core=true) {w : ℕ} (h : Classifier w) : 10≤w := by
  by_contra! lt
  obtain ⟨hw,m,s,hs,fit,all⟩ := h
  have three : Three (code m) :=
    ⟨reports_ok hw (by omega) hs (by decide : 1≤3) (all 3 (by decide) ⟨1,rfl⟩),
     reports_ok hw (by omega) hs (by decide : 1≤9) (all 9 (by decide) ⟨4,rfl⟩),
     reports_ok hw (by omega) hs (by decide : 1≤5) (all 5 (by decide) ⟨2,rfl⟩)⟩
  exact disprove three fit cert

end TM17.Probe
#print axioms TM17.Probe.lower
