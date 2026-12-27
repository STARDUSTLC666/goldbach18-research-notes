import RoomCheck
/-! Absolute motion from an arbitrary full configuration. The final
head position counts as visited; the final configuration may already
be at the first instant of the oscillation. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace New18.Room
open Motion
variable {x : FullConf} {i j n : ℕ}

private lemma hit_cases (s : State) (h b : Bool) :
    hit s h b=true ↔ (s=.M ∧ h=true ∧ b=false) ∨ (s=.F ∧ h=false ∧ b=true) := by
  cases s <;> cases h <;> cases b <;> decide

theorem hit_iff (x : FullConf) :
    hit x.1 (x.2 0) ((fullStep x).2 0)=true ↔ swings x := by
  rw [hit_cases]
  refine ⟨?_,classify x⟩
  intro a
  apply (two_updates x).mpr
  rcases a with ⟨s,h,b⟩|⟨s,h,b⟩
  · right
    have g : Motion.code x=(true,true,.F) := by rw [Motion.code,s,h];rfl
    have v : Motion.code (fullStep x)=(false,false,.M) := by
      change action (Motion.code x).2.2 ((fullStep x).2 0)=_
      rw [g,b];rfl
    simp only [drop,dir,g,v,and_self]
  left
  exact ⟨h,by rw [dir,Motion.code,s,h];rfl,b,by
    change (action (action x.1 (x.2 0)).2.2 ((fullStep x).2 0)).2.1=true
    rw [s,h,b];rfl⟩

lemma hit_clear (x : FullConf) :
    hit x.1 (x.2 0) ((fullStep x).2 0)=false ↔ ¬swings x := by
  rw [←hit_iff]
  simp

def delta (x : FullConf) : ℤ := if dir x then 1 else -1

def drift (x : FullConf) : ℕ → ℤ
  | 0 => 0
  | n+1 => drift x n + delta (run fullStep x n)

lemma drift_next (x : FullConf) (n : ℕ) :
    drift x (n+1)=delta x + drift (fullStep x) n := by
  induction n with
  | zero => simp [drift,run]
  | succ n ih =>
    have e : run fullStep x (n+1)=run fullStep (fullStep x) n := by
      rw [Nat.add_comm,run_add];rfl
    rw [drift,ih,e,drift,add_assoc]

def Stay (x : FullConf) (i j n : ℕ) : Prop :=
  (∀ u≤n, -(i:ℤ)≤drift x u ∧ drift x u≤j) ∧
  (∀ u<n, ¬swings (run fullStep x u))

theorem zero (x : FullConf) (i j : ℕ) : Stay x i j 0 := by
  constructor
  · intro u v
    rw [show u=0 by omega,drift]
    omega
  intro u v
  omega

lemma tail_run (x : FullConf) (n : ℕ) :
    run fullStep x (n+1)=run fullStep (fullStep x) n := by
  rw [Nat.add_comm,run_add];rfl

theorem step_right (d : dir x=true) :
    Stay x i j (n+1) ↔ 0<j ∧ ¬swings x ∧ Stay (fullStep x) (i+1) (j-1) n := by
  have e : delta x=1 := by rw [delta,d];rfl
  constructor
  · rintro ⟨v,w⟩
    have a := v 1 (by omega)
    rw [drift_next,e,drift] at a
    refine ⟨by omega,w 0 (by omega),?_,?_⟩
    · intro u h
      have b := v (u+1) (by omega)
      rw [drift_next,e] at b
      omega
    intro u h
    rw [←tail_run]
    exact w _ (by omega)
  rintro ⟨a,b,v,w⟩
  constructor
  · intro u h
    cases u with
    | zero => rw [drift];omega
    | succ u =>
      rw [drift_next,e]
      have := v u (by omega);omega
  intro u h
  cases u with
  | zero => exact b
  | succ u => rw [tail_run];exact w _ (by omega)

theorem step_left (d : dir x=false) :
    Stay x i j (n+1) ↔ 0< i ∧ ¬swings x ∧ Stay (fullStep x) (i-1) (j+1) n := by
  have e : delta x= -1 := by rw [delta,d];rfl
  constructor
  · rintro ⟨v,w⟩
    have a := v 1 (by omega)
    rw [drift_next,e,drift] at a
    refine ⟨by omega,w 0 (by omega),?_,?_⟩
    · intro u h
      have b := v (u+1) (by omega)
      rw [drift_next,e] at b
      omega
    intro u h
    rw [←tail_run]
    exact w _ (by omega)
  rintro ⟨a,b,v,w⟩
  constructor
  · intro u h
    cases u with
    | zero => rw [drift];omega
    | succ u =>
      rw [drift_next,e]
      have := v u (by omega);omega
  intro u h
  cases u with
  | zero => exact b
  | succ u => rw [tail_run];exact w _ (by omega)

end New18.Room
#print axioms New18.Room.hit_iff
#print axioms New18.Room.step_right
#print axioms New18.Room.step_left
