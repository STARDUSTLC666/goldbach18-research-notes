import Writeback68
/-! Translate exact finite-tape sweeps to the integer-tape statements
of the challenge. The mod-six predicate works on unbounded inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Wheel

abbrev C (p q : ℕ) := pair (8 : Fin 17) p q
abbrev H (s : ℕ) := output (2 : Fin 17) s

variable (v : Bool) {p q : ℕ}

theorem promote (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : passes q) :
    run (table v) (C p q) (2*(p+q)+13)=some (C (p+q) 2) := by
  have h := iterate_sound (bothPass v hp hq a b [] [])
  rwa [view_pairTape allZero_nil (allZero_cons (allZero_cons (allZero_cons allZero_nil))),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at h

theorem leftDrop (hp : 2≤p) (q : ℕ) (a : ¬passes p) :
    run (table v) (C p q) (2*(p+q)+7)=some (C (p-1) (q+1)) := by
  have h := iterate_sound (leftMiss v hp q a [] [])
  rwa [view_pairTape allZero_nil (allZero_cons allZero_nil),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at h

theorem rightDrop (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : ¬passes q) :
    run (table v) (C p q) (2*(p+q)+9)=some (C (p-1) (q+1)) := by
  have h := iterate_sound (rightMiss v hp hq a b [] [])
  rwa [view_pairTape allZero_nil (allZero_cons allZero_nil),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at h

theorem drop (hp : 2≤p) (hq : 2≤q) (a : ¬(passes p ∧ passes q)) :
    reaches (table v) (C p q) (C (p-1) (q+1)) := by
  by_cases h : passes p
  · exact ⟨_,by omega,rightDrop v hp hq h (fun b => a ⟨h,b⟩)⟩
  exact ⟨_,by omega,leftDrop v hp q h⟩

theorem allPrimes (hp : p.Prime) (hq : q.Prime) :
    run (table v) (C p q) (2*(p+q)+13)=some (C (p+q) 2) :=
  promote v hp.two_le hq.two_le (primePass hp) (primePass hq)

/-- Original pair rules, restricted to an initial square. -/
def Window (M : Machine 17) (n : ℕ) : Prop :=
  ∀ p q, 2≤p → 2≤q → p≤n → q≤n →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (C p q) (C (p+q) 2)) ∧
    (¬(Nat.Prime p ∧ Nat.Prime q) → reaches M (C p q) (C (p-1) (q+1)))

theorem through24 : Window (table v) 24 := by
  intro p q hp hq ep eq
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,by omega,allPrimes v a b⟩
  · intro bad
    apply drop v hp hq
    rwa [window hp ep, window hq eq]

theorem positive : (8 : Fin 17)≠2 ∧ run (table v) (blank 0) 17=some (C 2 2) ∧
    (∀ q,run (table v) (C 1 q) 2=some (H (q+1))) ∧
    (∀ n,step (table v) (H n)=none) ∧
    (∀ p q, Nat.Prime p → Nat.Prime q → reaches (table v) (C p q) (C (p+q) 2)) ∧
    Window (table v) 24 :=
  ⟨by decide,boot v,unit v,halt v,fun _ _ a b => ⟨_,by omega,allPrimes v a b⟩,through24 v⟩

end TM17.Wheel
#print axioms TM17.Wheel.promote
#print axioms TM17.Wheel.leftDrop
#print axioms TM17.Wheel.rightDrop
#print axioms TM17.Wheel.positive
