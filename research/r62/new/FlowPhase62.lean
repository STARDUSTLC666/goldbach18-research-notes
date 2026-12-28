import FlowDevice62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


/-- Reconstruct the true start time from the parity of the square. -/
def phase (c : ℤ) (u : ℕ) := if c%2=(u:ℤ)%2 then 0 else 1

theorem recover : Subword (along c u) n ↔ Trigger c (u+2*n+phase c u) := by
  rw [sampled,half]
  constructor
  · rintro (x|x)
    · have := (rises x.1).1
      have := parity (u+2*n)
      rwa [phase,ite_eq_left (by omega),add_zero]
    have := (rises x.1).1
    have := parity (u+2*n+1)
    rwa [phase,ite_eq_right (by omega)]
  intro x
  unfold phase at x
  split at x
  · exact .inl x
  exact .inr x

theorem identify (c : ℤ) (u n : ℕ) :
    detect machine (along c u) (n+31)=true ↔
      ∃ k : ℕ, Broken k ∧ c+1=k ∧ u+2*n+phase c u+5=atRow k 4 := by
  rw [read32,recover,Flow60.exact]

lemma delay (h : Trigger c t) : 21≤t := by
  have z := (pinpoint (burst_iff.mpr ⟨h.1,h.2.1⟩)).1
  by_contra! v
  have b : ∀ i : Fin 26, Flow60.Local.Away (run step blank i.val) := by
    unfold Flow60.Local.Away
    decide +kernel
  exact z (b ⟨t+5,by omega⟩)

theorem uniformStart (v : u≤21) :
    FullNoRepeat ↔ ∀ c n, detect machine (along c u) n=false := by
  rw [forbidden]
  constructor
  · intro x c n
    apply (Bool.not_eq_true _).mp
    intro g
    obtain ⟨j,_,y⟩ := (accurate _ _).mp g
    exact x c _ (recover.mp y)
  intro w c t g
  obtain ⟨n,b⟩ := (future c u).mpr ⟨t,v.trans (delay g),g⟩
  have e := (read32 _ _).mpr b
  rw [w] at e
  contradiction

end New18.Room.Flow62
#print axioms New18.Room.Flow62.recover
#print axioms New18.Room.Flow62.identify
#print axioms New18.Room.Flow62.uniformStart
