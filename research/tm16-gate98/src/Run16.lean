import Bound
/-! Only write and move are observed. Read bits follow from the blank start. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 12000
namespace TM17.Bound16

def ink {k : ℕ} (m : Machine k) (s : Fin k) (i : ℕ) :=
  (run m (blank s) i).bind fun c =>
    (act m c.1 (c.2 0)).map fun u => (u.1,u.2.1)

def Begins (m : Machine 16) (s : Fin 16) :=
  ∀ i, i<204 → ink m s i=some (writeBit (16+i),direction (16+i))

def canvas : ℕ → Tape 16
  | 0 => vacant 0
  | i+1 => moveTape (canvas i) (writeBit (16+i),direction (16+i),0)

def state (m : Machine 16) (s : Fin 16) (i : ℕ) :=
  ((run m (blank s) (i-16)).getD (blank s)).1

theorem scans : ∀ i : Fin 205, (canvas i.val).here=readBit (16+i.val) := by decide +kernel

variable {s : Fin 16} {m : Machine 16} {q : Q} {n : ℕ}

theorem alignStep (h : Begins m s) {i : ℕ} (l : i<204)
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

theorem live (h : Begins m s) (i : ℕ) (hi : i≤204) :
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

def haltAt {k : ℕ} (r : Machine k) (x : Config k) (t : ℕ) :=
  ∃ c, run r x t=some c ∧ step r c=none

def Missing (r : Machine 16) := ∃ q b, act r q b=none

theorem hasHole {i : ℕ} (h : haltAt m (blank s) i) : Missing m := by
  obtain ⟨c,_,g⟩ := h
  exact ⟨c.1,c.2 0,Option.map_eq_none_iff.mp g⟩

theorem stop204 (h : Begins m s) (g : Missing m) : haltAt m (blank s) 204 := by
  refine ⟨_,live h 204 le_rfl,?_⟩
  have z := endSlot (follows h) g
  change (act m (state m s 220) (canvas 204).here).map _ = none
  rw [show (canvas 204).here=readBit 220 from scans ⟨204,by decide⟩,z]
  rfl

theorem haltInk {i : ℕ} (h : haltAt m (blank s) i) : ink m s i=none := by
  obtain ⟨x,e,z⟩ := h
  unfold ink at *
  rw [e,Option.bind_some]
  rw [show act m x.1 (x.2 0)=none from Option.map_eq_none_iff.mp z]
  rfl

end TM17.Bound16
#print axioms TM17.Bound16.stop204
