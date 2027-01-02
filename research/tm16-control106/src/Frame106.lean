import Examples106
import Run105
/-! Generic projection to the head-relative integer tape of the task.
Adapted from Run105, without any numbering hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Pair106
open ZeroStart Infer105
def frame (z : Zip) : Frame := (z.state,cells z.back z.fore)
theorem seedEq (s : Fin 16) : frame (seed s)=(s,zero) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> simp [frame,seed,cells,zero]

variable {m : Table}
theorem next (z : Zip) : step m (frame z)=(tick m z).map frame := by
  obtain ⟨q,l,r⟩ := z
  have c : cells l r 0=front r := List.headD_eq_getD.symm
  simp only [step,frame,c,tick]
  cases m q (front r) with
  | none => rfl
  | some u =>
    obtain ⟨w,d,s⟩ := u
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem runs (z : Zip) (k : ℕ) :
    iter (step m) (frame z) k=(iter (tick m) z k).map frame := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (iter _ _ k).bind _ = ((iter _ _ k).bind _).map _
    rw [ih]
    cases iter (tick m) z k with
    | none => rfl
    | some u => exact next u

theorem stops (z : Zip) (k : ℕ) :
    Stops (step m) (frame z) k ↔ Stops (tick m) z k := by
  unfold Stops
  rw [runs]
  cases iter (tick m) z k with
  | none => simp
  | some u => simp [next]

def clearSide (d : Bool) (x : Tape) := ∀ i : ℤ, (if d then (0 ≤ i) else (i ≤ 0)) → x i=false
def Ray (m : Table) (x : Frame) :=
  ∃ w d, m x.1 false=some (w,d,x.1) ∧ clearSide d x.2

theorem advance {x : Frame} (h : Ray m x) : ∃ y, step m x=some y ∧ Ray m y := by
  obtain ⟨w,d,g,a⟩ := h
  have c := a 0 (by cases d <;> simp)
  simp only [step,c,g,Option.map_some,Option.some.injEq]
  refine ⟨_,rfl,w,d,g,?_⟩
  intro i l
  cases d with
  | false =>
    change i ≤ 0 at l
    change (if i+(-1)=0 then w else x.2 (i+(-1)))=false
    rw [ite_eq_right (by omega : i+(-1)≠0)]
    exact a (i+(-1)) (show i+(-1) ≤ 0 by omega)
  | true =>
    change 0 ≤ i at l
    change (if i+1=0 then w else x.2 (i+1))=false
    rw [ite_eq_right (by omega : i+1≠0)]
    exact a (i+1) (show 0 ≤ i+1 by omega)

theorem forever {x : Frame} (h : Ray m x) (k : ℕ) : ¬Stops (step m) x k := by
  induction k generalizing x with
  | zero =>
    obtain ⟨y,g,_⟩ := advance h
    rintro ⟨z,p,r⟩
    cases p;rw [g] at r;contradiction
  | succ k ih =>
    obtain ⟨y,g,a⟩ := advance h
    have e : iter (step m) x 1=some y := g
    intro hit
    exact ih a (stop_split e hit).2
end Pair106
#print axioms Pair106.forever
