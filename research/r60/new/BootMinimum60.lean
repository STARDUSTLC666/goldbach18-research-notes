import BootSeed60
/-! Count marked cells of the doubly infinite tape, without a window bound. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldbach18.Compact60

private theorem dot (i n : ℕ) : (zero n [true])[i]?.getD false = true ↔ i=n := by
  induction n generalizing i with
  | zero =>
    cases i <;> simp [zero,rep]
  | succ n ih =>
    cases i with
    | zero => simp [zero,rep]
    | succ i => exact (ih i).trans Nat.succ_inj.symm

theorem oneDot (s : Fin 17) (z : ℤ) : view (single s z)=(s, fun i => decide (i=z)) := by
  apply Prod.ext
  · cases z <;> rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  cases z with
  | ofNat n =>
    cases i with
    | negSucc j => simp [single,R,view]
    | ofNat j =>
      cases j with
      | zero =>
        change (zero n [true])[0]?.getD false = true ↔ _
        rw [dot]
        simp; omega
      | succ j =>
        change (zero n [true]).tail[j]?.getD false = true ↔ _
        rw [List.getElem?_tail,dot]
        simp; omega
  | negSucc n =>
    cases i with
    | negSucc j =>
      change (zero n [true])[j]?.getD false = true ↔ _
      rw [dot]
      simp
    | ofNat j =>
      change _ ↔ decide (Int.ofNat j = Int.negSucc n) = true
      have e : Int.ofNat j ≠ Int.negSucc n := by intro h; contradiction
      rw [decide_eq_false e]
      cases j <;> rfl

def canStart (n : ℕ) : Prop :=
  ∃ (s : Fin 17) (u : Finset ℤ), u.card=n ∧
    reaches tm (s, fun i => decide (i∈u)) (pair 14 2 2)

theorem minMarks : IsLeast {n | canStart n} 2 := by
  constructor
  · refine ⟨5,{-3,1},by decide,29,by decide,?_⟩
    have a : view two = ((5 : Fin 17), fun i : ℤ => decide (i∈({-3,1} : Finset ℤ))) := by
      apply Prod.ext
      · rfl
      funext i
      cases i with
      | negSucc j =>
        match j with
        | 0 | 1 | 2 | 3 | 4 => rfl
        | k+5 => simp [two,view,R]; omega
      | ofNat j =>
        match j with
        | 0 | 1 | 2 | 3 | 4 => rfl
        | k+5 =>
          change false = decide (Int.ofNat (k+5) ∈ ({-3,1} : Finset ℤ))
          symm
          apply decide_eq_false
          simp only [Finset.mem_insert,Finset.mem_singleton]
          rintro (h|h)
          · contradiction
          change Int.ofNat (k+5)=Int.ofNat 1 at h
          have ht := Int.ofNat.inj h
          omega
    exact a ▸ twoSeed
  · rintro n ⟨s,u,rfl,h⟩
    by_contra! a
    rcases (show u.card=0 ∨ u.card=1 by omega) with h0|h1
    · have e := Finset.card_eq_zero.mp h0
      subst u
      exact noBlank s (by simpa [blank] using h)
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp h1
    apply noSingle s z
    rw [oneDot]
    simpa using h

end Goldbach18.Compact60
#print axioms Goldbach18.Compact60.minMarks
