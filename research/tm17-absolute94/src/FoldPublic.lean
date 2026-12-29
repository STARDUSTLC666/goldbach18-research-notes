import FoldAbsolute
/-! A possible companion statement. It does not change the halt task. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Fold.Absolute
open Rows (Has Bad)

def counterexample (n : ℕ) : Prop :=
  4 ≤ n ∧ n % 2 = 0 ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

theorem badEq (n : ℕ) : Bad n ↔ counterexample n := Rows.badIff n

/-- The equation counts the whole tape, state and absolute head position.
The earlier of any two equal times bounds the least witness. -/
theorem challenge :
    (X 0 = ⟨0,0,fun _ => false⟩) ∧
    (∀ s : Fin 17, ∀ b, (act program s b).isSome=true) ∧
    ((∃ i j : ℕ, i<j ∧ X i=X j) ↔ ∃ n, counterexample n) ∧
    ((∀ i j : ℕ, i<j → X i≠X j) ↔
      ∀ n : ℕ, 4≤n → n%2=0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ∧
    (∀ i j : ℕ, i<j → X i=X j →
      X i=X (i+2) ∧ X i≠X (i+1) ∧ (j-i)%2=0 ∧
        ∃ n, counterexample n ∧ n≤i+1 ∧ ∀ m, counterexample m → n≤m) := by
  refine ⟨rfl,total,?_,?_,?_⟩
  · simp only [compare,←badEq]
    exact repeatIff
  · simp only [ne_eq,compare]
    exact nonrepeatIff
  intro i j h e
  obtain ⟨a,b,c,n,⟨bad,lo⟩,le⟩ := classifyRepeat h e
  exact ⟨a,b,c,n,(badEq n).mp bad,le,fun m g => lo m ((badEq m).mpr g)⟩

/-- At the B signal read the initial block strictly to the right.
The displayed counterexample is one plus the block length. -/
theorem readout (t : ℕ) (sig : Signal (relative (X t))) :
    ∃ n : ℕ, Least n ∧
      ∀ j : ℕ, (X t).tape ((X t).head + (j:ℤ) + 1)=true ↔ j+1<n := by
  obtain ⟨n,h,e⟩ := (exactSignal (projectTime t)).mp sig
  refine ⟨n,h,?_⟩
  intro j
  have a := rightOfPair 1 (n-1) j
  rw [← e] at a
  change (X t).tape ((X t).head + ((j+1:ℕ) : ℤ))=decide (j<n-1) at a
  rw [show (X t).head+(j:ℤ)+1=(X t).head+((j+1:ℕ) : ℤ) by omega,a,decide_eq_true_eq]
  omega

end TM17.Fold.Absolute
#print axioms TM17.Fold.Absolute.challenge
#print axioms TM17.Fold.Absolute.readout
