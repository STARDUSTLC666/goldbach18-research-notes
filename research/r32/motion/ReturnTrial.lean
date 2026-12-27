import RoomCycle
import Trial
import Modulo
import MoveRuns
/- A finite tape that avoids O and keeps turning cannot enter M on a zero. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace New18.Room.NoPort
open Motion
variable {x y : Conf} {s : State}

def Both (x : Conf) := ∀ y, Go x y → ∀ d : Bool, ∃ t, goDir (run step y t) ≠ d
structure Away (x : Conf) : Prop where
  avoids : ∀ y, Go x y → y.s ≠ .O
  both : Both x

lemma Away.next (a : Away x) (v : Go x y) : Away y :=
  ⟨fun _ e => a.avoids _ (chain v e),fun _ e => a.both _ (chain v e)⟩

lemma Away.dq (a : Away x) (f : x.s=.D ∨ x.s=.Q) :
    ((step x).s=.D ∨ (step x).s=.Q) ∧ goDir x=false := by
  have v := a.avoids _ (walk x)
  cases e : x.h <;> rcases f with h|h <;> simp [step,goDir,e,h,action] at v ⊢

lemma Away.notD (a : Away x) : x.s ≠ .D := by
  intro f
  have c (t : ℕ) : (run step x t).s=.D ∨ (run step x t).s=.Q := by
    induction t with
    | zero => exact .inl f
    | succ t ih => exact ((a.next ⟨t,rfl⟩).dq ih).1
  obtain ⟨t,w⟩ := a.both _ (stay x) false
  exact w ((a.next ⟨t,rfl⟩).dq (c t)).2


lemma Away.tried (l r : Tape) (u d : ℕ) (g : 0<d) (a : Away (trial l r u d)) : False := by
  induction d generalizing u with
  | zero => omega
  | succ d ih =>
    have z := a.next (trial_division beginTrial iteration endTrial l r (u+(d+1)+1) u
      (d+1) g rfl)
    split at z
    · exact z.notD rfl
    next h =>
      apply ih (u+1) _ z
      by_contra! e
      exact h (by rw [show d=0 by omega];exact one_dvd _)

lemma Away.inside (l r : Tape) (u s a b : ℕ) (pos : 1≤s) (h : Away (inner l r u s a b)) :
    False := by
  have e := h.next (remainder_loop iteration l r (a+b+1) u s a b pos rfl)
  rw [show u+s=u+s-1+1 by omega] at e
  have c := e.next (endTrial _ _ _ _ _)
  split at c
  · exact c.notD rfl
  next h => exact Away.tried _ _ _ _ (by omega) c

lemma no_left {r : Tape} (a : Away (L s [] r)) (v : action s false=(false,false,s)) : False := by
  have u (t : ℕ) : ∃ r', run step (L s [] r) t=L s [] r' := by
    induction t with
    | zero => exact ⟨r,rfl⟩
    | succ t ih =>
      obtain ⟨r',e⟩ := ih
      exact ⟨false::r',by rw [run,e];exact lstep v [] r'⟩
  obtain ⟨t,w⟩ := a.both _ (stay _) false
  obtain ⟨r',h⟩ := u t
  rw [h] at w
  exact w (congrArg (fun z => z.2.1) v)

end New18.Room.NoPort
#print axioms New18.Room.NoPort.Away.inside
