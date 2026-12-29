import MinStates
import Emit
/-! Relate the infinite-tape condition to finite computations on the two
zipper tapes of R100. The start time is measured from the blank input. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 46000000
namespace Windows
open ZeroStart
variable {σ : Type}

def checkWord (z : Sample) (m : Rules σ) (x : Zipper σ) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    match m x.state (front x.fore) with
    | none => false
    | some (w,d,s) =>
      (w == writeBit z i) && (d == direction z i) &&
        checkWord z m (swing x.back x.fore (w,d,s)) (i+1) k

theorem checkWord_eq (z : Sample) (m : Rules σ) (x : Zipper σ) (i k : ℕ) :
    follows z m x.state (cells x.back x.fore) i k = checkWord z m x i k := by
  induction k generalizing x i with
  | zero => rfl
  | succ k ih =>
    have center : cells x.back x.fore 0 = front x.fore := List.headD_eq_getD.symm
    rw [follows,center,checkWord]
    cases m x.state (front x.fore) with
    | none => rfl
    | some a =>
      obtain ⟨w,d,u⟩ := a
      have mv : shift (cells x.back x.fore) w d =
          cells (swing x.back x.fore (w,d,u)).back (swing x.back x.fore (w,d,u)).fore := by
        funext j
        cases d
        · exact (move_l _ _ _ _).symm
        · exact (move_r _ _ _ _).symm
      have eq : u = (swing x.back x.fore (w,d,u)).state := by cases d <;> rfl
      exact congrArg (fun a => (w == writeBit z i) && (d == direction z i) && a)
        ((congrArg₂ (fun s y => follows z m s y (i+1) k) eq mv).trans (ih _ _))

def atTime (z : Sample) (m : Rules σ) (s : σ) (t : ℕ) : Bool :=
  (iter (tick m) (seed s) t).any (fun x => checkWord z m x 16 z.size)

theorem found (z : Sample) (m : Rules σ) (s : σ) (t : ℕ) (h : atTime z m s t = true) :
    ∃ x : Zipper σ, iter (tick m) (seed s) t = some x ∧
      Emits z m x.state (cells x.back x.fore) := by
  unfold atTime at h
  cases e : iter (tick m) (seed s) t with
  | none => simp [e] at h
  | some x =>
    refine ⟨x,rfl,?_⟩
    rw [Emits,checkWord_eq]
    rw [e] at h
    exact h

def Exact (z : Sample) (t : ℕ) : Prop :=
  (∃ x, iter (tick TM100.Flip.prog) (seed TM100.Flip.S.H) t = some x ∧
    Emits z TM100.Flip.prog x.state (cells x.back x.fore)) ∧
  (∃ y, iter (tick FlipBound.witness17) (seed 0) t = some y ∧
    Emits z FlipBound.witness17 y.state (cells y.back y.fore)) ∧ Requires17 z

theorem sharp {z : Sample} {t : ℕ} (lo : Requires17 z)
    (yes : atTime z TM100.Flip.prog TM100.Flip.S.H t = true)
    (tight : atTime z FlipBound.witness17 0 t = true) : Exact z t :=
  ⟨found _ _ _ _ yes,found _ _ _ _ tight,lo⟩
end Windows
