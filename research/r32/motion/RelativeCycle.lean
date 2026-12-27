import ListRotation
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace New18.Room.Orbit31
open Motion
variable {c : Conf} {p : ℕ}

theorem predecessor (can : Canonical c) (v : Glide (step c)) : Glide c := by
  obtain ⟨s,l,b,r⟩ := c
  cases s <;> cases b <;> cases l <;> cases r <;> simp [Glide,step,action,push] at v ⊢
  all_goals
    rcases v with ⟨rfl,rfl⟩
    simp [Canonical,norm,push] at can

theorem relative_iff (hp : 0<p) (u : Canonical c) :
    run step c p=c ↔ Glide c ∨ (p%2=0 ∧ localPair (readout c)) := by
  constructor
  · intro h
    rcases relative hp h u with g|z
    · exact .inl g
    right
    have e : run fullStep (readout c) p=readout c := by rw [←readout_run,h]
    have m : ∀ n, run fullStep (readout c) n=readout c → n%2=0 := by
      intro n
      induction n using Nat.twoStepInduction with
      | zero => exact fun _ => rfl
      | one =>
        intro r
        have y := ((locked_iff _).mp z).1
        exact (y (congrArg dir r.symm)).elim
      | more n ih _ =>
        rw [Nat.add_comm n 2,run_add,show run fullStep (readout c) 2=readout c from z.1,Nat.add_comm 2 n,Nat.add_mod_right]
        exact ih
    exact ⟨m _ e,(local_iff _).mp z⟩
  rintro (v|v)
  · exact v.run_eq p
  apply readout_injective (NoPort.canon u ⟨p,rfl⟩) u
  rw [readout_run]
  exact ((classification hp).mpr v).1

theorem glide_iff_start {c : Conf} (u : Canonical c) (t : ℕ) : Glide (run step c t) ↔ Glide c := by
  constructor
  · induction t with
    | zero => exact id
    | succ t ih => exact fun h => ih (predecessor (NoPort.canon u ⟨t,rfl⟩) h)
  intro v
  rwa [v.run_eq]

theorem blank_repeat (i p : ℕ) (hp : 0<p) :
    run fullStep fullBlank (i+p) = run fullStep fullBlank i ↔
      p%2=0 ∧ localPair (run fullStep fullBlank i) := by
  rw [full_repeat_iff,run_add,relative_iff hp (canonical_blank_run i),glide_iff_start (show Canonical blank from canonical_blank_run 0),full_run]
  have n : ¬Glide blank := by simp [blank,Glide]
  exact or_iff_right n

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.predecessor
#print axioms New18.Room.Orbit31.relative_iff
#print axioms New18.Room.Orbit31.blank_repeat
