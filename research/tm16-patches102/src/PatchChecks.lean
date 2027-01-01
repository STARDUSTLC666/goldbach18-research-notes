import StreamDeletion
/-! Two false positives of a limited set of interface tests.
States are named A...P as in NidoSen's Quick16 table. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
namespace QuickStream.Patch
open ZeroStart QuickStream.Deletion

def one : Rules (Fin 16)
  | 0, true => some (true,false,9)
  | 10, true => some (false,false,7)
  | 4, true => none
  | q,b => some (table q b)

def two : Rules (Fin 16)
  | 2, true => some (true,false,3)
  | 3, false => some (true,false,10)
  | 0, false => none
  | q,b => some (table q b)

abbrev R := Rules (Fin 16)
def packaged (p : R) : Program16 := fun q => (p q false,p q true)

theorem frameStep (p : R) (z : QZ) :
    step (packaged p) (frame z) = (tick p z).map frame := by
  rcases z with ⟨q,l,r⟩
  have c : cells l r 0 = front r := List.headD_eq_getD.symm
  have e : read (packaged p) q (front r) = p q (front r) := by cases front r <;> rfl
  simp only [step,frame,c,tick,e]
  cases p q (front r) with
  | none => rfl
  | some a =>
    obtain ⟨w,d,k⟩ := a
    cases d
    · apply congrArg some
      exact Prod.ext rfl (funext (fun i => (move_l l r w i).symm))
    · apply congrArg some
      exact Prod.ext rfl (funext (fun i => (move_r l r w i).symm))

theorem carry (p : R) (z : QZ) (t : ℕ) :
    iter (step (packaged p)) (frame z) t = (iter (tick p) z t).map frame := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter _ _ t).bind _ = ((iter _ _ t).bind _).map _
    rw [ih]
    cases iter (tick p) z t with
    | none => rfl
    | some q => exact frameStep p q

def test (p : R) (z : QZ) (t : ℕ) : Bool :=
  match iter (tick p) z t with
  | none => false
  | some y => (tick p y).isNone

theorem sim {p : R} {z : QZ} {t : ℕ} (yes : test p z t = true) :
    Stops (step (packaged p)) (frame z) t := by
  unfold test at yes
  cases e : iter (tick p) z t with
  | none => simp [e] at yes
  | some y =>
    have die : tick p y = none := by simpa [e] using yes
    exact ⟨_,by rw [carry,e];rfl,by rw [frameStep,die];rfl⟩

theorem first : Stops (step (packaged one)) (frame (seed 0)) 686 := by
  apply sim
  decide +kernel

theorem second : Stops (step (packaged two)) (frame (seed 3)) 482 := by
  apply sim
  decide +kernel

end QuickStream.Patch
#print axioms QuickStream.Patch.first
#print axioms QuickStream.Patch.second
