import BoundaryLeft
import BridgeStep
/-! The closed left region depends only on seven rows of the table.
Transport its invariant to any machine sharing these rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.SharedLeft
open Relay.Boundary (Safe safeStep)

def Core (m : Machine 17) : Prop :=
  ∀ q, q=1 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=11 ∨ q=12 → m q = Relay.machine q

theorem bridge (o : Bridge.Slots) : Core (Bridge.table o) := by
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

variable {m : Machine 17} {x : Config 17}
theorem coreStep (same : Core m) (s : Safe x) : ∃ y, step m x=some y ∧ Safe y := by
  have agree : m x.1=Relay.machine x.1 := by
    apply same
    cases s <;> dsimp only <;> decide
  obtain ⟨y,eq,sy⟩ := safeStep s
  exact ⟨y,by unfold step;rw [agree];exact eq,sy⟩

theorem coreRun (same : Core m) (s : Safe x) (n : ℕ) :
    ∃ y, run m x n=some y ∧ Safe y := by
  induction n with
  | zero => exact ⟨x,rfl,s⟩
  | succ n ih =>
    obtain ⟨z,g,sz⟩ := ih
    obtain ⟨y,eq,sy⟩ := coreStep same sz
    refine ⟨y,?_,sy⟩
    change (run m x n).bind (step m) = _
    rw [g]
    exact eq

theorem noGate (s : Safe x) : x.1≠3 := by cases s <;> dsimp only <;> decide

theorem noTrial (s : Safe x) (e t : ℕ) (l r : Bits) :
    x ≠ view (Bridge.trial e t l r) := by
  intro eq
  subst x
  cases s with
  | b u guard =>
    let f : ℕ → Bool := fun i => (zero (e+1) (true::zero (t+1) (true::l)))[i]?.getD false
    have read (i : ℕ) : f i=true ↔
        e+1≤i ∧ (true::zero (t+1) (true::l))[i-(e+1)]?.getD false=true := by
      simp only [f,zero,read_rep,Bool.false_eq_true,and_false,false_or]
    have far : f (e+t+3)=true := by
      rw [read,show e+t+3-(e+1)=(t+1)+1 by omega]
      refine ⟨by omega,?_⟩
      rw [List.getElem?_cons_succ]
      simp [zero,read_rep]
    have near : f (e+1)=true := by simp [read]
    have bad := guard (.negSucc (e+t+3)) (.negSucc (e+2)) (.negSucc (e+1))
      (by omega) (by omega) (by omega) far near
    change f (e+2)=true at bad
    rw [read,show e+2-(e+1)=1 by omega] at bad
    have h : (zero (t+1) (true::l))[0]?.getD false=true := bad.2
    simp [zero,read_rep] at h

end TM17.SharedLeft
#print axioms TM17.SharedLeft.coreRun
#print axioms TM17.SharedLeft.noTrial
