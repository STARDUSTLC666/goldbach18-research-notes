import Witness
/-! Exactly matching instruction windows at two genuine times of a
single blank execution. This only concerns detection at the Q picture. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S

structure Twin (u t n : ℕ) : Prop where
  room : n-2 ≤ u
  apart : u+n ≤ t
  prior : ∀ i, i ≤ n-3 → slot (u-i) = slot (t-i)
  nextSlots : ∀ i, i ≤ n-5 → slot (u+i) = slot (t+i)
  leftEdge : slot (u-(n-2))=(J,true) ∧ slot (t-(n-2))=(P,true)
  rightEdge : slot (u+(n-4))=(G,false) ∧ slot (t+(n-4))=(G,true)
  further : slot (u+(n-3))=(H,false) ∧ slot (t+(n-3))=(G,true)

theorem twins {n t : ℕ} (h : Least n) (a : First t) : ∃ u, Twin u t n := by
  have big := large h.1
  obtain ⟨last,u,le,past⟩ := bothPoints h a
  have := past.enough
  refine ⟨u,by omega,le,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases i with _|(_|i)
    · exact past.q.trans last.q.symm
    · exact past.turn.trans last.turn.symm
    · exact (past.p _ (by omega) (by omega)).trans (last.p _ (by omega) (by omega)).symm
  · intro i hi
    rcases i with _|(_|i)
    · exact past.q.trans last.q.symm
    · exact past.m.trans last.m.symm
    · exact (past.g _ (by omega) (by omega)).trans (last.g _ (by omega) (by omega)).symm
  · exact ⟨by rw [show n-2=n-5+3 by omega];exact past.before,last.p _ (by omega) (by omega)⟩
  · exact ⟨by rw [show n-4=n-5+1 by omega];exact past.endG,last.g _ (by omega) (by omega)⟩
  · exact ⟨by rw [show n-3=n-5+2 by omega];exact past.h,last.g _ (by omega) (by omega)⟩

def slotsAt (b f t : ℕ) : (Fin (b+1) → S × Bool) × (Fin (f+1) → S × Bool) :=
  (fun i => slot (t-i.val),fun i => slot (t+i.val))
def statesAt (b f t : ℕ) : (Fin (b+1) → S) × (Fin (f+1) → S) :=
  (fun i => (slot (t-i.val)).1,fun i => (slot (t+i.val)).1)

theorem sameSlots {n u t : ℕ} (a : Twin u t n) {b f : ℕ}
    (x : b ≤ n-3) (y : f ≤ n-5) : slotsAt b f u=slotsAt b f t := by
  exact Prod.ext (funext fun i => a.prior _ (by omega)) (funext fun i => a.nextSlots _ (by omega))

theorem sameStates {n u t : ℕ} (a : Twin u t n) {b f : ℕ}
    (x : b ≤ n-3) (y : f ≤ n-4) : statesAt b f u=statesAt b f t := by
  refine Prod.ext (funext fun i => congrArg Prod.fst (a.prior _ (by omega))) ?_
  funext i
  change (slot (u+i.val)).1=(slot (t+i.val)).1
  by_cases small : i.val ≤ n-5
  · exact congrArg Prod.fst (a.nextSlots _ small)
  rw [show i.val=n-4 by omega,a.rightEdge.1,a.rightEdge.2]

theorem earlyWindow {n t : ℕ} (h : Least n) (a : First t) {b f : ℕ}
    (x : b ≤ n-3) (y : f ≤ n-5)
    (accept : ((Fin (b+1) → S × Bool) × (Fin (f+1) → S × Bool)) → Prop)
    (trueHit : accept (slotsAt b f t)) :
    ∃ u, b ≤ u ∧ u+f < t ∧ accept (slotsAt b f u) := by
  have big := large h.1
  obtain ⟨u,v⟩ := twins h a
  have := v.apart
  have := v.room
  exact ⟨u,by omega,by omega,by rwa [sameSlots v x y]⟩

end TM16.Bridge
#print axioms TM16.Bridge.twins
#print axioms TM16.Bridge.sameStates
#print axioms TM16.Bridge.earlyWindow
