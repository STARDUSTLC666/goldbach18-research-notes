import BootNine57
/-! Abstract transformation profile only. No realization by plugging
these ten points into a physical transition table is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
namespace Goldbach18.Port56.Profile57
variable {k : ℕ}

def symbolic (k m : ℕ) : Prop :=
  ∃ (f : Fin k → Fin k) (read : (Fin k → Fin k) → Bool),
    ∀ q, 4 ≤ q → q ≤ m → (read (wave f (q-3)) = true ↔ q.Prime)

theorem tenNeeded (s : symbolic k 25) : 10 ≤ k := by
  by_contra! h
  obtain ⟨f,read,w⟩ := s
  have bad (i j : ℕ) (a : 0 < i) (b : i ≤ 22) (c : 0 < j) (d : j ≤ 22)
      (e : wave f i=wave f j) (x : (i+3).Prime) (y : ¬(j+3).Prime) : False := by
    have p := w (i+3) (by omega) (by omega)
    have q := w (j+3) (by omega) (by omega)
    rw [Nat.add_sub_cancel,e] at p
    rw [Nat.add_sub_cancel] at q
    exact y (q.mp (p.mpr x))
  rcases mirrorNine (show k ≤ 9 by omega) f with e|e|e|e|e|e|e <;>
    exact bad _ _ (by decide) (by decide) (by decide) (by decide) e
      (by decide +kernel) (by decide +kernel)

def ten (i : Fin 10) : Fin 10 :=
  match i.val with
  | 0 => 1 | 1 => 0
  | 2 => 3 | 3 => 4 | 4 => 2
  | 5 => 6 | 6 => 7 | 7 => 8 | 8 => 9 | _ => 5

def readTen (w : Fin 10 → Fin 10) : Bool :=
  decide (w 0=0 ∧ w 2≠2 ∧ (w 5≠7 ∨ w 2=4))

theorem to34 (q : ℕ) (h : 4 ≤ q) (b : q ≤ 34) :
    readTen (wave ten (q-3)) = true ↔ q.Prime := by
  interval_cases q <;> decide +kernel

theorem exactBudget : IsLeast {k | symbolic k 25} 10 := by
  constructor
  · exact ⟨ten,readTen,fun q a b => to34 q a (by omega)⟩
  exact fun _ h => tenNeeded h

theorem at35 : readTen (wave ten (35-3))=true ∧ ¬(35:ℕ).Prime := by decide +kernel
end Goldbach18.Port56.Profile57
#print axioms Goldbach18.Port56.Profile57.to34
#print axioms Goldbach18.Port56.Profile57.exactBudget
#print axioms Goldbach18.Port56.Profile57.at35
