import LiftRows
/-! The first right-composite branch among the proved macrosteps. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
namespace TM17.Lift

def safePrefix : ℕ → Bool
  | 0 => true
  | i+1 => safePrefix i && decide ((atIndex i).p.Prime → (atIndex i).q.Prime)

theorem safePrefix_sound {n : ℕ} (h : safePrefix n=true) {i : ℕ} (lt : i<n) :
    (atIndex i).p.Prime → (atIndex i).q.Prime := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [safePrefix,Bool.and_eq_true] at h
    by_cases e : i=n
    · rw [e];exact of_decide_eq_true h.2
    exact ih h.1 (by omega)

theorem early : safePrefix 112=true := by decide +kernel

theorem startGap : atIndex 112=⟨89,8,0⟩ := by decide +kernel

theorem endGap : atIndex 113=⟨95,2,1⟩ := by
  rw [atIndex,startGap]
  decide +kernel

theorem firstGap :
    (∀ i, i<112 → ((atIndex i).p.Prime → (atIndex i).q.Prime)) ∧
    (atIndex 112).p.Prime ∧ ¬(atIndex 112).q.Prime ∧
    (atIndex 112).total=98 ∧ (atIndex 113).total=99 ∧
    run board (blank 0) (clock 112)=some (Frame.config ⟨89,8,0⟩) ∧
    run board (blank 0) (clock 113)=some (Frame.config ⟨95,2,1⟩) := by
  refine ⟨fun _ lt => safePrefix_sound early lt,?_⟩
  have a := (timeline 112).2
  have b := (timeline 113).2
  rw [startGap] at a
  rw [endGap] at b
  rw [startGap,endGap]
  exact ⟨by decide,by decide,rfl,rfl,a,b⟩
end TM17.Lift
#print axioms TM17.Lift.firstGap
