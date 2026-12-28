import UnarySampleKit
/-! Independent unary passes with arbitrary fusion of their final states.
Each pass has its own initial state and arbitrary deterministic transition.
The tests may be infinite. A period certificate is exact for this model. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Tracks57
open Finset GoldbachCircleToolkit.UnarySample

variable {k r b : ℕ} {D P : ℕ → Prop}

def Tracks (k r : ℕ) (D P : ℕ → Prop) : Prop :=
  ∃ T : Finset ℕ, T.card ≤ r ∧
    ∃ (start : ↥T → Fin k) (step : ↥T → Fin k → Fin k)
      (answer : (↥T → Fin k) → Prop),
      ∀ q, D q → (P q ↔ answer (fun a => (step a)^[q-3] (start a)))

def Enough (k : ℕ) (S : Finset ℕ) (D P : ℕ → Prop) : Prop :=
  ∀ i j, D i → D j → (∀ p ∈ S, clash k p (i-3) (j-3)) → (P i ↔ P j)

theorem criterion :
    Tracks k r D P ↔
    ∃ S ⊆ Icc 1 k, S.card ≤ r ∧ Enough k S D P := by
  constructor
  · rintro ⟨T, ht, start, step, answer, h⟩
    choose p hp hpos using (fun a : ↥T => orbit_period (start a) (step a))
    refine ⟨univ.image p, ?_, card_image_le.trans ?_, ?_⟩
    · intro a ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      exact hp x
    · simpa using ht
    intro i j hi hj he
    have eq : (fun a => (step a)^[i-3] (start a)) =
        (fun a => (step a)^[j-3] (start a)) := by
      funext a
      exact hpos a _ _ (he _ (mem_image_of_mem p (mem_univ a)))
    rw [h i hi, h j hj, eq]
  rintro ⟨S, hs, size, ok⟩
  have lo (a : ↥S) : 1 ≤ a.val := (mem_Icc.mp (hs a.property)).1
  have hi (a : ↥S) : a.val ≤ k := (mem_Icc.mp (hs a.property)).2
  let state (q : ℕ) (a : ↥S) : Fin k := position (lo a) (hi a) (q-3)
  let answer (v : ↥S → Fin k) := ∃ q, D q ∧ P q ∧ state q = v
  refine ⟨S, size, (fun a => ⟨0, (lo a).trans (hi a)⟩),
    (fun a => advance (lo a)), answer, ?_⟩
  intro q hq
  change P q ↔ ∃ i, D i ∧ P i ∧ state i = state q
  refine ⟨fun h => ⟨q,hq,h,rfl⟩, ?_⟩
  rintro ⟨i, hi', e, he⟩
  apply (ok _ _ hi' hq ?_).mp e
  intro p hp
  let a : ↥S := ⟨p, hp⟩
  exact (position_eq_iff (lo a) (hi a) _ _).mp (congrFun he a)

def band (b q : ℕ) : Prop := 4 ≤ q ∧ q ≤ b
abbrev good (r b : ℕ) := Tracks 7 r (band b) Nat.Prime

theorem mono {b' : ℕ} (h : good r b) (le : b' ≤ b) : good r b' := by
  obtain ⟨t, e, x, f, g, h⟩ := h
  exact ⟨t, e, x, f, g, fun q hq => h q ⟨hq.1,hq.2.trans le⟩⟩

theorem extra {s : ℕ} (h : good r b) (le : r ≤ s) : good s b := by
  obtain ⟨t, e, x, f, g, h⟩ := h
  exact ⟨t, e.trans le, x, f, g, h⟩

/-- Implication used for queries to any number of unrelated power maps.
A common clash suffices for every state, including adaptively selected states. -/
theorem all_functions {i j : ℕ} :
    (∀ f : Fin k → Fin k, f^[i] = f^[j]) ↔ ∀ p ∈ Icc 1 k, clash k p i j := by
  constructor
  · intro h p hp
    obtain ⟨lo, hi⟩ := mem_Icc.mp hp
    apply (position_eq_iff lo hi i j).mp
    unfold position
    rw [h]
  intro h f
  funext z
  obtain ⟨p, hp, e⟩ := orbit_period z f
  exact e i j (h p hp)

end Goldbach18.Tracks57
#print axioms Goldbach18.Tracks57.criterion
#print axioms Goldbach18.Tracks57.all_functions
