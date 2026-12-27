import RoomExact
/-! Apply every exact finite-window bound to the specified blank orbit.
The sampled starts need only be unbounded. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace New18.Room
open Motion
open Head (pos pos_step)
variable {x : FullConf} {n m t : ℕ}

theorem Locked.pendulum (h : Locked x) (v : ℕ) :
    drift x v=0 ∨ drift x v=delta x := by
  have z := h.2
  change (0:ℤ)+delta x+delta (fullStep x)=0 at z
  induction v using Nat.twoStepInduction with
  | zero => exact .inl rfl
  | one => exact .inr (by rw [drift_next,drift,add_zero])
  | more v ih _ =>
    rw [drift_next,drift_next,h.1]
    omega

theorem drift_pos (t v : ℕ) :
    pos (t+v)=pos t+drift (run fullStep fullBlank t) v := by
  induction v with
  | zero => simp [drift]
  | succ v ih =>
    rw [←Nat.add_assoc,pos_step,ih,drift,←run_add,add_assoc]
    rfl

def Held (t m n : ℕ) :=
  ∃ a : ℤ, ∀ v≤n, a≤pos (t+v) ∧ pos (t+v)<a+m

theorem hold (h : alarm t) (m2 : 2≤m) (n : ℕ) : Held t m n := by
  have l : Locked (run fullStep fullBlank t) := (locked_iff _).mpr h
  let d := delta (run fullStep fullBlank t)
  have a : d=1 ∨ d= -1 := by unfold d delta;split <;> omega
  refine ⟨min (pos t) (pos t+d),?_⟩
  intro v _
  rw [drift_pos]
  have b : drift (run fullStep fullBlank t) v=0 ∨
      drift (run fullStep fullBlank t) v=d := l.pendulum v
  omega

theorem Exact.trigger (e : Exact m n) (h : Held t m (n+1)) :
    alarm (t+n) := by
  obtain ⟨a,v⟩ := h
  change swings (run fullStep fullBlank (t+n))
  rw [run_add,←locked_iff]
  apply e.captured _ (a-pos t)
  intro i l
  have := v i l
  rw [drift_pos] at this
  omega

theorem Exact.test (e : Exact m n) (m2 : 2≤m) (s : ℕ → ℕ) (u : ∀ b, ∃ k, b<s k) :
    FullNoRepeat ↔ ∀ k, ¬Held (s k) m (n+1) := by
  constructor
  · intro g k h
    obtain ⟨j,l,v⟩ := (revisit _).mp (e.trigger h)
    exact g _ _ l v
  rw [sampled s u]
  exact fun a k h => a k (hold h m2 _)

theorem Exact.test_GB (e : Exact m n) (m2 : 2≤m) (s : ℕ → ℕ) (u : ∀ b, ∃ k, b<s k) :
    GB ↔ ∀ k, ¬Held (s k) m (n+1) :=
  full_equivalence.symm.trans (e.test m2 s u)

end New18.Room
#print axioms New18.Room.Locked.pendulum
#print axioms New18.Room.hold
#print axioms New18.Room.Exact.trigger
#print axioms New18.Room.Exact.test_GB
