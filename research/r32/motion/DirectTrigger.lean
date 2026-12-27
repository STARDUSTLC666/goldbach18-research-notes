import RelativeCycle
import LockO
import LockHistory
/- A machine-only reduction from the R-start blank tape. Neither the
Goldbach equivalence nor the timed arithmetic classification of the
blank computation is invoked in the proof of direct. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace New18.Room.Orbit31
variable {i j t : ℕ}

theorem direct_entry (t : ℕ) :
    firstLocked fullBlank (t+1) ↔ Oentry (run fullStep fullBlank t) := by
  by_cases lo : 4≤t
  · exact late_entry fullBlank t lo
  rw [first_iff_portal,portal_iff,Oentry]
  have v : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases v with rfl|rfl|rfl|rfl <;> decide +kernel

theorem before_lock (h : Locked (run fullStep fullBlank i)) :
    ∃ t < i, Oentry (run fullStep fullBlank t) := by
  induction i with
  | zero =>
    have q := (local_iff _).mp h
    exact False.elim (by simp [run,localPair,fullBlank] at q)
  | succ i ih =>
    by_cases k : Locked (run fullStep fullBlank i)
    · obtain ⟨t,l,v⟩ := ih k
      exact ⟨t,by omega,v⟩
    exact ⟨i,by omega,(direct_entry _).mp ((first_iff_portal _ _).mpr ⟨k,h⟩)⟩

theorem direct_return (l : i<j) :
    run fullStep fullBlank i=run fullStep fullBlank j ↔
    (j-i)%2=0 ∧ ∃ t < i, Oentry (run fullStep fullBlank t) := by
  have e := blank_repeat i (j-i) (by omega)
  rw [Nat.add_sub_of_le l.le,←local_iff,eq_comm] at e
  rw [e]
  constructor
  · exact fun h => ⟨h.1,before_lock h.2⟩
  rintro ⟨u,t,lt,v⟩
  have x := propagate ((locked_iff _).mp v.portal.2) (i-(t+1))
  change Motion.swings (run fullStep (run fullStep fullBlank (t+1)) (i-(t+1))) at x
  rw [←run_add,Nat.add_sub_of_le lt] at x
  exact ⟨u,(locked_iff _).mpr x⟩

theorem direct : FullNoRepeat ↔ ∀ t, ¬Oentry (run fullStep fullBlank t) := by
  constructor
  · intro h t u
    exact h (t+1) (t+3) (by omega)
      ((direct_return (by omega : t+1<t+3)).mpr ⟨by omega,t,by omega,u⟩)
  intro ok i j l e
  obtain ⟨_,t,_,v⟩ := (direct_return l).mp e
  exact ok t v

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.direct_entry
#print axioms New18.Room.Orbit31.direct_return
#print axioms New18.Room.Orbit31.direct
