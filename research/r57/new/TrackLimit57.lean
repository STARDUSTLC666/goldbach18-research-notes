import PeriodTracks57
/-! Small verified sets of opposite-labelled pairs. The verifier checks
at most 128 subsets of periods, never the space of transition tables. -/
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 12000
namespace Goldbach18.Tracks57
open Finset GoldbachCircleToolkit.UnarySample

lemma exclude {r b : ℕ} (M : Finset (ℕ × ℕ))
    (actual : ∀ z ∈ M, (4 ≤ z.1 ∧ z.1 ≤ b) ∧ (4 ≤ z.2 ∧ z.2 ≤ b) ∧
      ¬ (z.1.Prime ↔ z.2.Prime))
    (cover : ∀ S ∈ (Icc 1 7).powerset, S.card ≤ r →
      ∃ z ∈ M, ∀ p ∈ S, clash 7 p (z.1-3) (z.2-3)) :
    ¬good r b := by
  intro h
  obtain ⟨S, sub, size, ok⟩ := criterion.mp h
  obtain ⟨z, hz, miss⟩ := cover S (mem_powerset.mpr sub) size
  obtain ⟨l, u, bad⟩ := actual z hz
  exact bad (ok _ _ l u miss)

theorem upper1 : ¬good 1 25 := by
  apply exclude {(13,25), (7,22), (9,23)}
  · decide +kernel
  · decide +kernel

theorem upper2 : ¬good 2 49 := by
  apply exclude {(13,25), (19,49), (9,37), (7,49), (9,29), (11,46)}
  · decide +kernel
  · decide +kernel

theorem upper3 : ¬good 3 215 := by
  apply exclude {(11,95), (17,77), (9,149), (5,215), (11,116)}
  · decide +kernel
  · decide +kernel

theorem upper4 : ¬good 4 427 := by
  apply exclude {(11,95), (11,221), (17,77), (7,427), (9,149)}
  · decide +kernel
  · decide +kernel

theorem upper (r : ℕ) : ¬good r 437 := by
  intro h
  obtain ⟨S, sub, _, ok⟩ := criterion.mp h
  have miss : ∀ p ∈ Icc 1 7, clash 7 p (17-3) (437-3) := by decide +kernel
  exact (by decide +kernel : ¬(Nat.Prime 17 ↔ Nat.Prime 437))
    (ok 17 437 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (fun p hp => miss p (sub hp)))

end Goldbach18.Tracks57
#print axioms Goldbach18.Tracks57.upper1
#print axioms Goldbach18.Tracks57.upper2
#print axioms Goldbach18.Tracks57.upper3
#print axioms Goldbach18.Tracks57.upper4
#print axioms Goldbach18.Tracks57.upper
