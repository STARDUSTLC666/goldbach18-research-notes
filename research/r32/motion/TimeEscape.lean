import DirectTrigger
import AllCycles
import RoomBlank
/-! A uniform deadline on confined runs gives a purely mechanical
prefix test for the R-start blank trace. No arithmetic classification
of the trace is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace New18.Room.Time32
open Motion Orbit31

variable (b : ℕ → ℕ)
  (force : ∀ (x : FullConf) (m : ℕ) (a : ℤ),
    (∀ i ≤ b m, a≤drift x i ∧ drift x i < a+(m:ℤ)) →
    ∃ i ≤ b m, swings (run fullStep x i))

lemma trigger_band {t : ℕ} (h : Oentry (run fullStep fullBlank t)) (i : ℕ) :
    inside (t+2) (drift fullBlank i) := by
  unfold inside
  by_cases hi : i≤t+1
  · have p := drift_range fullBlank i
    unfold inside at p
    omega
  have p := drift_range fullBlank (t+1)
  unfold inside at p
  have u : Locked (run fullStep fullBlank (t+1)) := h.portal.2
  have d := u.pendulum (i-(t+1))
  have eq := drift_join fullBlank (t+1) (i-(t+1))
  rw [Nat.add_sub_cancel' (by omega : t+1 ≤ i)] at eq
  unfold delta at d
  split at d <;> omega

include force in
theorem escape_prefix (m : ℕ) (a : ℤ)
    (ok : ∀ t < b m, ¬Oentry (run fullStep fullBlank t)) :
    ∃ i ≤ b m, drift fullBlank i < a ∨ a+(m:ℤ)≤drift fullBlank i := by
  by_contra! stays
  obtain ⟨i,hi,g⟩ := force fullBlank m a stays
  obtain ⟨t,lt,v⟩ := before_lock ((locked_iff _).mpr g)
  exact ok t (lt.trans_le hi) v

include force in
theorem escape_iff :
    (∀ t, ¬Oentry (run fullStep fullBlank t)) ↔
    ∀ m : ℕ, 1≤m → ∀ a : ℤ,
      ∃ i ≤ b m, drift fullBlank i < a ∨ a+(m:ℤ)≤drift fullBlank i := by
  constructor
  · exact fun ok m _ a => escape_prefix b force m a (fun t _ => ok t)
  intro test t h
  obtain ⟨i,_,d⟩ := test (2*(t+2)+1) (by omega) (-((t+2:ℕ):ℤ))
  have a := trigger_band h i
  unfold inside at a
  omega

include force in
theorem escape_sampled (r : ℕ → ℕ) (big : ∀ N, ∃ j, N≤r j) :
    (∀ t, ¬Oentry (run fullStep fullBlank t)) ↔
    ∀ j, ∃ i ≤ b (2*r j+1), ¬inside (r j) (drift fullBlank i) := by
  constructor
  · intro ok j
    obtain ⟨i,hi,d⟩ := (escape_iff b force).mp ok (2*r j+1) (by omega) (-(r j:ℤ))
    exact ⟨i,hi,by unfold inside;omega⟩
  intro test t h
  obtain ⟨j,lo⟩ := big (t+2)
  obtain ⟨i,_,d⟩ := test j
  have a := trigger_band h i
  unfold inside at a d
  omega

include force in
theorem escape_symmetric :
    (∀ t, ¬Oentry (run fullStep fullBlank t)) ↔
    ∀ m : ℕ, 1≤m → ∃ i ≤ b (2*m+1), ¬inside m (drift fullBlank i) := by
  constructor
  · exact fun ok m _ => (escape_sampled b force id (fun n => ⟨n,le_rfl⟩)).mp ok m
  intro h t u
  obtain ⟨i,_,e⟩ := h (t+2) (by omega)
  exact e (trigger_band u i)

include force in
theorem no_repeat_escape :
    FullNoRepeat ↔ ∀ m : ℕ, 1≤m → ∀ a : ℤ,
      ∃ i ≤ b m, drift fullBlank i < a ∨ a+(m:ℤ)≤drift fullBlank i :=
  direct.trans (escape_iff b force)

end New18.Room.Time32
#print axioms New18.Room.Time32.trigger_band
#print axioms New18.Room.Time32.escape_iff
#print axioms New18.Room.Time32.escape_sampled
#print axioms New18.Room.Time32.escape_symmetric
#print axioms New18.Room.Time32.no_repeat_escape
