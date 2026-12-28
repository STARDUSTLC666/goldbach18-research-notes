import DualTotal
import DualBlock
/-! Exact halting times, an obstruction to all row-14 entries, and
a stronger family of unreachable signals after the first row-12 success. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Dual.Reset

theorem exactClock (o : Hole) (t : ℕ) :
    Rows.HaltAt (table o) (signal 7 5) t ↔ clock o = some t := by
  have all := total o
  unfold Outcome at all
  cases val : clock o with
  | none =>
    rw [val] at all
    constructor
    · intro h
      obtain ⟨_,f,_⟩ := all (t+1)
      rw [afterStop h (show t<t+1 by omega)] at f
      contradiction
    · exact nofun
  | some n =>
    rw [val] at all
    obtain ⟨x,g,_,s⟩ := all
    have d : Rows.HaltAt (table o) (signal 7 5) n := ⟨x,g.dest,s⟩
    constructor
    · intro h
      rcases lt_trichotomy n t with lt|eq|gt
      · obtain ⟨_,f,_⟩ := h
        rw [afterStop d lt] at f
        contradiction
      · rw [eq]
      · have c := g.dest
        rw [afterStop h gt] at c
        contradiction
    · intro e
      cases e
      exact d

theorem endless (o : Hole) (h : clock o = none) :
    ∀ t, ∃ y, run (table o) (signal 7 5) t = some y := by
  have a := total o
  rw [h] at a
  intro t
  obtain ⟨y,g,_⟩ := a t
  exact ⟨y,g⟩

theorem signalBarrier (o : Hole) (p q : ℕ) (hp : 8≤p) (hq : 2≤q) (t : ℕ) :
    run (table o) (signal 7 5) t ≠ some (signal p q) := by
  intro h
  exact Result.clearAll (total o) h p q hp hq rfl

theorem noLaterEntry (o : Hole) {s : ℕ} (lo : 14≤s) (ev : s%2=0)
    {y : Config 17} (entry : Rows.Row pair' s y) :
    ¬reaches (table o) (signal 7 5) y := blockLater (verdict o) lo ev entry

theorem noFourteenEntry (o : Hole) {y : Config 17} (entry : Rows.Row pair' 14 y) :
    ¬reaches (table o) (signal 7 5) y :=
  noLaterEntry o (by decide) (by decide) entry

theorem twoSlotObstruction (o : Hole) {base : ℕ} (bound : base≤12) :
    ¬Rows.Reset (table o) pair' signal base := by
  intro r
  obtain ⟨_,h,e⟩ := r 7 5 earliestTwelve bound (by decide)
  exact noFourteenEntry o e h

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.exactClock
#print axioms TM17.Dual.Reset.endless
#print axioms TM17.Dual.Reset.signalBarrier
#print axioms TM17.Dual.Reset.noLaterEntry
#print axioms TM17.Dual.Reset.noFourteenEntry
#print axioms TM17.Dual.Reset.twoSlotObstruction
