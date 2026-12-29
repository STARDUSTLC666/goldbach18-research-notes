import AtlasBound
import Task16
/-! Only write and move are observed. Read bits follow from the blank start. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 12000
namespace TM17.Atlas
open Bound16 (readBit writeBit direction ink canvas state)

def Begins (m : Machine 16) (s : Fin 16) :=
  ∀ i, i<193 → ink m s i=some (writeBit (16+i),direction (16+i))

theorem scans : ∀ i : Fin 205, (canvas i.val).here=readBit (16+i.val) := by decide +kernel

variable {s : Fin 16} {m : Machine 16} {q : Q} {n : ℕ}

theorem alignStep (h : Begins m s) {i : ℕ} (l : i<193)
    (v : run m (blank s) i=some (state m s (16+i), (view (canvas i)).2)) :
    run m (blank s) (i+1)=some (state m s (16+(i+1)), (view (canvas (i+1))).2) ∧
    act m (state m s (16+i)) (readBit (16+i)) =
      some (writeBit (16+i),direction (16+i),state m s (16+i+1)) := by
  have a := h i l
  unfold ink at a
  rw [v,Option.bind_some] at a
  change Option.map _ (act m (state m s (16+i)) (canvas i).here)=_ at a
  obtain ⟨⟨w,d,r⟩,b,z⟩ := Option.map_eq_some_iff.mp a
  change (w,d)=(writeBit (16+i),direction (16+i)) at z
  cases z
  have stepEq : run m (blank s) (i+1)=some (r,(view (canvas (i+1))).2) := by
    change (run m (blank s) i).bind (step m)=_
    rw [v, Option.bind_some, canvas, moveTape_view]
    unfold step
    change Option.map _ (act m (state m s (16+i)) (canvas i).here)=_
    rw [b]
    rfl
  have sr : state m s (16+i+1)=r := by
    rw [state,show 16+i+1-16=i+1 by omega,stepEq]
    rfl
  rw [←Nat.add_assoc,sr,←scans ⟨i,by omega⟩]
  exact ⟨stepEq,b⟩

theorem live (h : Begins m s) (i : ℕ) (hi : i≤193) :
    run m (blank s) i=some (state m s (16+i),(view (canvas i)).2) := by
  induction i with
  | zero =>
    change some (blank s)=some (s,(view (vacant (0:Fin 16))).2)
    rw [view_vacant];rfl
  | succ i ih => exact (alignStep h (by omega) (ih (by omega))).1

theorem follows (h : Begins m s) : Consistent m (state m s) := by
  intro j lo hi
  obtain ⟨i,rfl⟩ : ∃ i, j=16+i := ⟨j-16,by omega⟩
  exact (alignStep h (by omega) (live h i (by omega))).2

theorem observes {m : Machine 16} (a : Bound16.Agrees m 193) :
    Consistent m (state m 0) := by
  apply follows
  intro i g
  exact (a i g).trans (Bound16.refMoves _ (by omega))
end TM17.Atlas
