import DualGrow
import DualCells
-- Generated certificates. All transitions are checked by the kernel.
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000
namespace TM17.Dual.Reset

theorem case0LJ0LA : Outcome (some (false,false,9),some (false,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (false,false,0)) (view f0)) rfl
  intro u
  exact ⟨_,10,by decide,rfl,Run.refl _⟩

theorem case0LJ1LA : Outcome (some (false,false,9),some (true,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (true,false,0)) (view f0)) rfl
  intro u
  exact ⟨_,11,by decide,rfl,Run.refl _⟩

theorem case0LJ1RA : Outcome (some (false,false,9),some (true,true,0)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 3 (Path.empty (some (false,false,9),some (true,true,0)) (view f0)) rfl
  intro u
  exact ⟨_,9,by decide,rfl,Run.refl _⟩

theorem case0LJ1RD : Outcome (some (false,false,9),some (true,true,3)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,9),some (true,true,3)) (view f0)) rfl
  intro u
  exact ⟨_,7,by decide,rfl,Run.refl _⟩

theorem case0LJ1RK : Outcome (some (false,false,9),some (true,true,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,9),some (true,true,10)) (view f0)) rfl
  intro u
  exact ⟨_,8,by decide,rfl,Run.refl _⟩

theorem case0LQ0LA : Outcome (some (false,false,16),some (false,false,0)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 2 (Path.empty (some (false,false,16),some (false,false,0)) (view f0)) rfl
  intro u
  exact ⟨_,6,by decide,rfl,Run.refl _⟩

theorem case0LQ0LK : Outcome (some (false,false,16),some (false,false,10)) none := by
  unfold Outcome
  rw [←firstView]
  apply sustain 8 6 41 1 (Path.empty (some (false,false,16),some (false,false,10)) (view f0)) rfl
  intro u
  exact ⟨_,5,by decide,rfl,Run.refl _⟩

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.case0LQ0LK
