import AllCycles
/-! Exact local condition for entering a physical cycle in one step,
on an arbitrary two-sided binary tape starting in any of the 18 states. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace New18.Room.Orbit31
open Motion

def portal (x : FullConf) := ¬Locked x ∧ Locked (fullStep x)

theorem entry_iff (x : FullConf) :
    (¬Locked x ∧ Locked (fullStep x)) ↔
      ((x.1=.O ∧ x.2 0=true) ∨ (x.1=.J ∧ x.2 0=false)) ∧
      x.2 1=true ∧ x.2 2=false := by
  rw [local_iff,local_iff,localPair,localPair]
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [fullStep,action,h]

theorem portal_iff (x : FullConf) :
    portal x ↔ ((x.1=.O ∧ x.2 0=true) ∨ (x.1=.J ∧ x.2 0=false)) ∧
      x.2 1=true ∧ x.2 2=false := entry_iff x

theorem entry_M {x : FullConf} (h : portal x) :
    (fullStep x).1=.M ∧ (fullStep x).2 0=true ∧ (fullStep x).2 1=false ∧
    (fullStep x).2 (-1)=true ∧ (fullStep (fullStep x)).1=.F := by
  rcases (portal_iff _).mp h with ⟨⟨s,v⟩|⟨s,v⟩,b,c⟩ <;> simp [fullStep,action,s,v,b,c]

theorem entry_predecessor (x : FullConf) :
    portal (fullStep x) ↔
      (((x.1=.D ∧ x.2 0=false) ∨ (x.1=.J ∧ x.2 0=true)) ∧ x.2 1=true ∨
        (x.1=.E ∧ x.2 0=false) ∧ x.2 1=false) ∧ x.2 2=true ∧ x.2 3=false := by
  rw [portal_iff]
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [fullStep,action,h]

theorem entry_left {x : FullConf} (h : portal (fullStep x)) :
    (fullStep x).2 (-1)=false := by
  rcases (entry_predecessor _).mp h with ⟨⟨⟨s,v⟩|⟨s,v⟩,_⟩|⟨⟨s,v⟩,_⟩,_⟩ <;>
    simp [fullStep,action,s,v]

def firstLocked (x : FullConf) (i : ℕ) :=
  Locked (run fullStep x i) ∧ ∀ j < i, ¬Locked (run fullStep x j)

theorem first_iff_portal (x : FullConf) (i : ℕ) :
    firstLocked x (i+1) ↔ portal (run fullStep x i) := by
  constructor
  · exact fun h => ⟨h.2 i (by omega),h.1⟩
  rintro ⟨h,g⟩
  refine ⟨g,?_⟩
  intro j l a
  have b := propagate ((locked_iff _).mp a) (i-j)
  rw [←run_add,Nat.add_sub_cancel' (by omega : j ≤ i)] at b
  exact h ((locked_iff _).mpr b)

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.entry_iff
#print axioms New18.Room.Orbit31.entry_M
#print axioms New18.Room.Orbit31.entry_predecessor
#print axioms New18.Room.Orbit31.entry_left
#print axioms New18.Room.Orbit31.first_iff_portal
