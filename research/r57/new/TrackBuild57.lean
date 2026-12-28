import PeriodTracks57
/-! Explicit optimal lengths attainable with several seven-state passes. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
namespace Goldbach18.Tracks57
open Finset GoldbachCircleToolkit.UnarySample

lemma gap {p i j : ℕ} (x : 4 ≤ i) (lt : i < j) (h : clash 7 p (i-3) (j-3)) :
    10 - p ≤ i ∧ p ∣ j-i := by
  rcases h with h | ⟨a, b, e⟩
  · omega
  refine ⟨by omega, ?_⟩
  rw [show j-i = (j-3)-(i-3) by omega]
  exact (Nat.modEq_iff_dvd' (by omega)).mp e

lemma build {S : Finset ℕ} {b r : ℕ} (sub : S ⊆ Icc 1 7) (size : S.card ≤ r)
    (h : ∀ i j : ℕ, 4 ≤ i → i < j → j ≤ b → (∀ p ∈ S, clash 7 p (i-3) (j-3)) →
      (i.Prime ↔ j.Prime)) : good r b := by
  apply criterion.mpr
  refine ⟨S, sub, size, ?_⟩
  intro i j hi hj e
  rcases lt_trichotomy i j with l|rfl|l
  · exact h i j hi.1 l hj.2 e
  · exact Iff.rfl
  apply Iff.symm
  apply h j i hj.1 l hi.2
  intro p hp
  rcases e p hp with r | ⟨a,b,c⟩
  · exact .inl r.symm
  · exact .inr ⟨b,a,c.symm⟩

theorem lower1 : good 1 24 := by
  apply build (S:={6}) (by decide) (by decide)
  intro i j x lt y e
  have h6 := gap x lt (e 6 (by decide))
  have period : 6 ∣ j-i := h6.2
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) period
  have bound : 4 ≤ i := by omega
  have check (q : ℕ) (a : 4 ≤ q) (b : q ≤ 24) :
      q.Prime ↔ q % 6 = 1 ∨ q % 6 = 5 := by
    interval_cases q <;> decide +kernel
  rw [check i x (by omega), check j (by omega) y]
  have eq : i % 6 = j % 6 := (Nat.modEq_iff_dvd' lt.le).mpr period
  rw [eq]

theorem lower2 : good 2 48 := by
  apply build (S:={6,7}) (by decide) (by decide)
  intro i j x lt y e
  have h6 := gap x lt (e 6 (by decide))
  have h7 := gap x lt (e 7 (by decide))
  have period : 42 ∣ j-i := Nat.lcm_dvd (h6.2) h7.2
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) period
  have bound : 4 ≤ i := by omega
  have eq : j = i + 42 := by omega
  subst j
  have hi : i ≤ 6 := by omega
  interval_cases i <;> decide +kernel

theorem lower3 : good 3 214 := by
  apply build (S:={5,6,7}) (by decide) (by decide)
  intro i j x lt y e
  have h5 := gap x lt (e 5 (by decide))
  have h6 := gap x lt (e 6 (by decide))
  have h7 := gap x lt (e 7 (by decide))
  have period : 210 ∣ j-i := Nat.lcm_dvd (Nat.lcm_dvd (h5.2) h6.2) h7.2
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) period
  have bound : 5 ≤ i := by omega
  omega

theorem lower4 : good 4 426 := by
  apply build (S:={3,4,5,7}) (by decide) (by decide)
  intro i j x lt y e
  have h3 := gap x lt (e 3 (by decide))
  have h4 := gap x lt (e 4 (by decide))
  have h5 := gap x lt (e 5 (by decide))
  have h7 := gap x lt (e 7 (by decide))
  have period : 420 ∣ j-i := Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h3.2) h4.2) h5.2) h7.2
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) period
  have bound : 7 ≤ i := by omega
  omega

theorem lower5 : good 5 436 := by
  apply build (S:={2,3,4,5,7}) (by decide) (by decide)
  intro i j x lt y e
  have h2 := gap x lt (e 2 (by decide))
  have h3 := gap x lt (e 3 (by decide))
  have h4 := gap x lt (e 4 (by decide))
  have h5 := gap x lt (e 5 (by decide))
  have h7 := gap x lt (e 7 (by decide))
  have period : 420 ∣ j-i := Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (h2.2) h3.2) h4.2) h5.2) h7.2
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) period
  have bound : 8 ≤ i := by omega
  have eq : j = i + 420 := by omega
  subst j
  have hi : i ≤ 16 := by omega
  interval_cases i <;> decide +kernel

end Goldbach18.Tracks57
#print axioms Goldbach18.Tracks57.lower1
#print axioms Goldbach18.Tracks57.lower2
#print axioms Goldbach18.Tracks57.lower3
#print axioms Goldbach18.Tracks57.lower4
#print axioms Goldbach18.Tracks57.lower5
