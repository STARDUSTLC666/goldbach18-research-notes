import LockEntry
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace New18.Room.Orbit31

def Oentry (x : FullConf) := x.1=.O ∧ x.2 0=true ∧ x.2 1=true ∧ x.2 2=false

theorem Oentry.portal {x : FullConf} (h : Oentry x) : portal x :=
  (portal_iff x).mpr ⟨.inl ⟨h.1,h.2.1⟩,h.2.2⟩

lemma O_prev (x : FullConf) :
    Oentry (fullStep x) ↔
      ((x.1=.D ∧ x.2 0=false) ∨ (x.1=.J ∧ x.2 0=true)) ∧
      x.2 1=true ∧ x.2 2=true ∧ x.2 3=false := by
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [Oentry,fullStep,action,h]

theorem O_prev2 (x : FullConf) :
    Oentry (run fullStep x 2) ↔
      ((x.1=.K ∧ x.2 0=true ∧ x.2 1=false) ∨ (x.1=.E ∧ x.2 0=false ∧ x.2 1=true)) ∧
      x.2 2=true ∧ x.2 3=true ∧ x.2 4=false := by
  change Oentry (fullStep (fullStep x)) ↔ _
  rw [O_prev]
  obtain ⟨s,t⟩ := x
  cases s <;> cases h : t 0 <;> simp [fullStep,action,h]

def observes (x : FullConf) (s : State) (a : Bool) := x.1=s ∧ x.2 0=a

lemma O_flat (x : FullConf) (h : Oentry (run fullStep x 2))
    (z : (run fullStep x 2).2 (-2)=false) :
    observes x .E false ∧ observes (fullStep x) .J true := by
  rcases (O_prev2 x).mp h with ⟨⟨s,a,b⟩|⟨s,a,b⟩,_⟩
  · simp [run,fullStep,s,a,b,action] at z
  simp [observes,fullStep,s,a,b,action]

lemma E_prev (x : FullConf) (h : observes (fullStep x) .E false)
    (z : (fullStep x).2 (-1)=false) :
    observes x .E true ∧ x.2 (-1)=false := by
  obtain ⟨s,t⟩ := x
  cases s <;> cases a : t 0 <;> simp [observes,fullStep,action,a] at h z ⊢
  exact h

lemma E_prev2 (x : FullConf) (h : observes (fullStep x) .E true)
    (z : (fullStep x).2 (-1)=false) : observes x .E true := by
  obtain ⟨s,t⟩ := x
  cases s <;> cases a : t 0 <;> simp [observes,fullStep,action,a] at h z ⊢

lemma shift_EJ (x : FullConf) (h : observes x .E false)
    (j : observes (fullStep x) .J true) (z : (run fullStep x 2).2 (-3)=false) :
    x.2 (-1)=false := by
  have f : x.2 1=true := by simpa [fullStep,h.1,h.2,action] using j.2
  simpa [run,fullStep,h.1,h.2,f,action] using z

theorem flat_history (x : FullConf) (h : Oentry (run fullStep x 4))
    (z : (run fullStep x 4).2 (-2)=false) (v : (run fullStep x 4).2 (-3)=false) :
    observes x .E true ∧ observes (fullStep x) .E true ∧
    observes (run fullStep x 2) .E false ∧ observes (run fullStep x 3) .J true := by
  obtain ⟨a,b⟩ := O_flat (run fullStep x 2) h z
  have c := shift_EJ _ a b v
  obtain ⟨d,e⟩ := E_prev (fullStep x) a c
  exact ⟨E_prev2 x d e,d,a,b⟩

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.O_prev
#print axioms New18.Room.Orbit31.O_prev2
#print axioms New18.Room.Orbit31.flat_history
