import LockEntry
/-! J reading zero can occur only during the first four instants,
even on arbitrary tapes. Both branches of the one-step criterion
are genuine, and the four-instant cutoff is sharp. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace New18.Room.Orbit31

def Jzero (x : FullConf) := x.1=.J ∧ x.2 0=false

theorem J_prev (x : FullConf) :
    Jzero (fullStep x) ↔ x.1=.E ∧ x.2 0=false ∧ x.2 1=false := by
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [Jzero,fullStep,action,h]

theorem J_prev2 (x : FullConf) :
    Jzero (run fullStep x 2) ↔ x.1=.R ∧ x.2 0=false ∧ x.2 1=false ∧ x.2 2=false := by
  change Jzero (fullStep (fullStep x)) ↔ _
  rw [J_prev]
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [fullStep,action,h]

theorem J_prev3 (x : FullConf) :
    Jzero (run fullStep x 3) ↔ x.1=.P ∧ x.2 0=true ∧ x.2 (-1)=false ∧ x.2 1=false := by
  rw [show 3=(2:ℕ)+1 from rfl,tail_run,J_prev2]
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [fullStep,action,h]

theorem J_prev4 (x : FullConf) : ¬Jzero (run fullStep x 4) := by
  rw [show 4=(3:ℕ)+1 from rfl,tail_run,J_prev3]
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [fullStep,action,h]

theorem J_transient (x : FullConf) {t : ℕ} (v : Jzero (run fullStep x t)) : t≤3 := by
  by_contra! e
  rw [show t=t-4+4 by omega, run_add] at v
  exact J_prev4 _ v

theorem late_entry (x : FullConf) (t : ℕ) (lo : 4≤t) :
    firstLocked x (t+1) ↔
      (run fullStep x t).1=.O ∧ (run fullStep x t).2 0=true ∧
      (run fullStep x t).2 1=true ∧ (run fullStep x t).2 2=false := by
  rw [first_iff_portal,portal_iff]
  constructor
  · rintro ⟨⟨s,a⟩|e,b,c⟩
    · exact ⟨s,a,b,c⟩
    have := J_transient x e
    omega
  exact fun e => ⟨.inl ⟨e.1,e.2.1⟩,e.2.2⟩

def edge_J : FullConf := (.P, fun i => decide (i=0 ∨ i=2))

theorem sharp_J : Jzero (run fullStep edge_J 3) ∧ firstLocked edge_J 4 := by
  constructor
  · exact (J_prev3 _).mpr ⟨rfl,rfl,rfl,rfl⟩
  exact (first_iff_portal _ 3).mpr ((portal_iff _).mpr ⟨.inr ⟨rfl,rfl⟩,rfl,rfl⟩)

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.J_transient
#print axioms New18.Room.Orbit31.sharp_J
#print axioms New18.Room.Orbit31.late_entry
