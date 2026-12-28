import DriftMatch59
/-! Tests for the first composite missed by R57. A second four-test
set forces two disjoint erasures and pinpoints an interior window. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Goldbach18.Drift59
open Finset Port56 Strip58 Seed55
variable {g : Plug}

theorem four (pr : Progress g)
    (ok : ∀ q ∈ ({11,13,21,25} : Finset ℕ), RightAtTwo g q) :
    Marked g 11 ∨ Marked g 13 := by
  obtain ⟨q,t,p,h⟩ := hits (enough (Subset.refl _)) pr ok
  simp only [mem_insert,mem_singleton] at t
  rcases t with rfl|rfl|rfl|rfl
  · exact .inl h
  · exact .inr h
  · exact (show ¬Nat.Prime 21 by decide +kernel) p |>.elim
  exact (show ¬Nat.Prime 25 by decide +kernel) p |>.elim

theorem before25 (pr : Progress g) (ok : ∀ q, 2 ≤ q → q ≤ 24 → RightAtTwo g q)
    (a : ¬Marked g 11) (b : ¬Marked g 13) : ¬RightAtTwo g 25 := by
  intro h
  apply (not_or.mpr ⟨a,b⟩)
  apply four pr
  intro q t
  simp only [mem_insert,mem_singleton] at t
  by_cases k : q=25
  · exact k.symm ▸ h
  exact ok q (by omega) (by omega)

theorem fixed23 (pr : Progress g)
    (ok : ∀ q ∈ ({23,30,33,35} : Finset ℕ), RightAtTwo g q) : Marked g 23 := by
  have f := ok 23 (by decide)
  rcases menu pr with a|a|a
  · exact marked pr (by decide +kernel) a (by decide +kernel) f (ok 30 (by decide))
  · exact marked pr (by decide +kernel) a (by decide +kernel) f (ok 33 (by decide))
  exact marked pr (by decide +kernel) a (by decide +kernel) f (ok 35 (by decide))

theorem windows23 (pr : Progress g)
    (ok : ∀ q ∈ ({23,30,33,35} : Finset ℕ), RightAtTwo g q) :
    Writes (board g) 14 2 23 25 2 2 ∧
      ∀ n w, Trace (board g) 14 2 23 25 2 n w →
        (∃ i, i < n ∧ 4 ≤ (w i).p ∧ (w i).p ≤ 15 ∧ erase w i) ∧
        (∃ i, i < n ∧ 16 ≤ (w i).p ∧ (w i).p ≤ 27 ∧ erase w i) ∧
        (∃ i, i < n ∧ 8 ≤ (w i).p ∧ (w i).p ≤ 19 ∧ erase w i) := by
  have h := fixed23 pr ok
  refine ⟨h.count,?_⟩
  intro n w tr
  exact ⟨h.twelve tr 4 le_rfl (by decide),h.twelve tr 16 (by decide) (by decide),
    h.twelve tr 8 (by decide) (by decide)⟩

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.four
#print axioms Goldbach18.Drift59.before25
#print axioms Goldbach18.Drift59.fixed23
#print axioms Goldbach18.Drift59.windows23
