import TimeRoom
import TimeEscape
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace New18.Room.Time32
open Motion Orbit31

theorem sliding_exit (x : FullConf) (t m : ℕ) (a : ℤ)
    (free : ¬Locked (run fullStep x (t+deadline m))) :
    ∃ i ≤ deadline m, drift x (t+i)<a ∨ a+(m:ℤ)≤drift x (t+i) := by
  by_contra! safe
  apply free
  rw [run_add,local_iff]
  apply local_by_deadline _ m (a-drift x t)
  intro i h
  have u := safe i h
  rw [drift_join] at u
  omega

theorem blank_exit :
    FullNoRepeat ↔ ∀ m : ℕ, 1≤m → ∀ a : ℤ,
      ∃ i ≤ deadline m, drift fullBlank i < a ∨ a+(m:ℤ)≤drift fullBlank i :=
  no_repeat_escape deadline forced

theorem sliding_iff :
    FullNoRepeat ↔ ∀ t m : ℕ, 1≤m → ∀ a : ℤ,
      ∃ i ≤ deadline m, drift fullBlank (t+i)<a ∨ a+(m:ℤ)≤drift fullBlank (t+i) := by
  constructor
  · intro h t m _ a
    apply sliding_exit fullBlank t m a
    intro u
    obtain ⟨v,_,q⟩ := before_lock u
    exact direct.mp h v q
  intro h
  apply blank_exit.mpr
  simpa only [zero_add] using h 0

theorem sparse_exit (r : ℕ → ℕ) (big : ∀ N, ∃ j, N≤r j) :
    FullNoRepeat ↔ ∀ j, ∃ i ≤ deadline (2*r j+1), ¬inside (r j) (drift fullBlank i) :=
  direct.trans (escape_sampled deadline forced r big)

theorem gb_of_exit (r : ℕ → ℕ) (big : ∀ N, ∃ j, N≤r j) :
    GB ↔ ∀ j, ∃ i ≤ deadline (2*r j+1), ¬inside (r j) (drift fullBlank i) :=
  full_equivalence.symm.trans (sparse_exit r big)
end New18.Room.Time32
#print axioms New18.Room.Time32.sliding_exit
#print axioms New18.Room.Time32.blank_exit
#print axioms New18.Room.Time32.sliding_iff
#print axioms New18.Room.Time32.sparse_exit
#print axioms New18.Room.Time32.gb_of_exit
