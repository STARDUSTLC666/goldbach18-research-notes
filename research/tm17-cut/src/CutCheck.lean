import CutJump
/-! Short-circuit divisibility test for kernel reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cut.Jump

def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => if n < d*d then true else
      if n%d=0 then false else trial n k (d+1)

theorem trial_spec (n k d : ℕ) (enough : n < d+k) :
    trial n k d = true ↔ ∀ m, d≤m → m≤n.sqrt → ¬m∣n := by
  have size := Nat.sqrt_le_self n
  induction k generalizing d with
  | zero =>
    rw [trial]
    exact ⟨fun _ m a b => by omega,fun _ => rfl⟩
  | succ k ih =>
    rw [trial]
    split
    · rename_i over
      have h : ¬d≤n.sqrt := fun le => (Nat.not_le.mpr over) (Nat.le_sqrt.mp le)
      exact ⟨fun _ m a b => by omega,fun _ => rfl⟩
    rename_i inside
    have le : d≤n.sqrt := Nat.le_sqrt.mpr (by omega)
    split
    · rename_i bad
      exact ⟨fun h => by contradiction,fun h =>
        (h d le_rfl le (Nat.dvd_of_mod_eq_zero bad)).elim⟩
    rename_i good
    have hh := ih (d+1) (by omega)
    refine Iff.trans hh ?_
    constructor
    · intro h m lo hi
      by_cases eq : d=m
      · subst m
        exact fun dvd => good (Nat.dvd_iff_mod_eq_zero.mp dvd)
      exact h m (by omega) hi
    exact fun h m lo hi => h m (by omega) hi

def isPrime (n : ℕ) := decide (2≤n) && trial n n 2

theorem prime_spec (n : ℕ) : isPrime n=true ↔ n.Prime := by
  rw [isPrime,Bool.and_eq_true,decide_eq_true_eq,trial_spec _ _ _ (by omega),
    Nat.prime_def_le_sqrt]

end TM17.Cut.Jump
#print axioms TM17.Cut.Jump.prime_spec
