import Nine56
/-! The three possible languages after eight correct cases. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {k : ℕ} {U V : ℕ → Prop}

def Same (U V : ℕ → Prop) : Prop := ∀ q, 2≤q → (U q ↔ V q)

theorem change_test (a : Test f U) (w : Same U V) : Test f V where
  yes i l r h := a.yes i l r ((w _ (by omega)).mpr h)
  no i l r h := a.no i l r (fun u => h ((w _ (by omega)).mp u))

theorem firstA (d : Reader f k) (h : Nine f) (e : d.slot 2=d.slot 7) :
    Same d.language A := by
  intro q lo
  unfold Reader.language A
  by_cases low : q-2<7
  · rw [base d h low];omega
  rw [at_tail d (by decide) e (by omega : 2≤q-2),base d h (by omega)]
  omega

theorem firstB (d : Reader f k) (h : Nine f) (e : d.slot 4=d.slot 7) :
    Same d.language B := by
  intro q lo
  unfold Reader.language B
  by_cases low : q-2<7
  · rw [base d h low];omega
  rw [at_tail d (by decide) e (by omega : 4≤q-2),base d h (by omega)]
  omega

theorem firstF (d : Reader f k) (h : Nine f) (e : d.slot 6=d.slot 7) :
    Same d.language F := by
  intro q lo
  unfold Reader.language F
  by_cases low : q-2<7
  · rw [base d h low];omega
  rw [at_tail d (by decide) e (by omega : 6≤q-2),base d h (by omega)]
  omega

theorem three (d : Reader f k) (hk : k≤7) (h : Nine f) :
    k=7 ∧ (Same d.language A ∨ Same d.language B ∨ Same d.language F) := by
  obtain ⟨e,a⟩ := lock d hk h
  exact ⟨e,a.imp (firstA d h) (Or.imp (firstB d h) (firstF d h))⟩

theorem tests (d : Reader f k) (hk : k≤7) (h : Nine f) :
    Test f A ∨ Test f B ∨ Test f F := by
  rcases (three d hk h).2 with a|a|a
  · exact .inl (change_test d.test a)
  · exact .inr (.inl (change_test d.test a))
  exact .inr (.inr (change_test d.test a))

theorem miss11 (d : Reader f k) (hk : k≤7) (h : Nine f) : ¬RightAtTwo f 11 := by
  intro real
  have g := (((d.test.exact (by decide : 2≤11)).mp real).mpr (by decide)).2
  rcases (three d hk h).2 with a|a|a <;>
    have := (a 11 (by decide)).mp g <;> simp only [A,B,F] at this <;> omega

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.three
#print axioms Goldbach18.Port56Tail.tests
#print axioms Goldbach18.Port56Tail.miss11
