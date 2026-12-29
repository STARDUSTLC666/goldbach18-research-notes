import PairMarks
/-! The witness is extremal. A congruence and an odd-row corollary. -/
set_option autoImplicit false
namespace TM101.Row
open ZeroStart

theorem optimal (n : ℕ) (big : 5 ≤ n) (ok : HasPair n) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧
      (∀ i j : ℕ, i.Prime → j.Prime → i+j=n → i ≤ p ∧ q ≤ j) ∧
      ZeroStart.Path step (double n) (view (printPair p q [] (pad false 2 []))) := by
  rw [doubleShape n big]
  rcases two n big with ⟨no,_⟩|⟨p,q,a,b,e,hi,c,d⟩
  · exact False.elim (no ok)
  refine ⟨p,q,a,b,e,?_,liftPath d⟩
  intro i j ip jp eq
  have := maxFirst hi c i j ip jp eq
  omega

theorem modSix (n : ℕ) (big : 10 ≤ n) (h : n%6=4) :
    (∃ t, Stops step (single n) t) ↔ ¬ HasPair n := by
  rw [singleIff _ (by omega)]
  have no : ¬ (n-1).Prime := by
    intro p
    exact (Nat.prime_def_lt'.mp p).2 3 (by decide) (by omega) (by omega)
  exact ⟨And.right, fun f => ⟨no,f⟩⟩

theorem oddRow (n : ℕ) (big : 5 ≤ n) (h : n%2=1) :
    (∃ t, Stops step (single n) t) ↔ ¬ (n-2).Prime := by
  rw [singleIff n big]
  have no : ¬ (n-1).Prime := by
    intro p
    have := odd_or_two' p
    omega
  constructor
  · exact fun f p => f.2 ⟨n-2,2,p,by decide,by omega⟩
  intro np
  refine ⟨no,?_⟩
  rintro ⟨p,q,a,b,e⟩
  have x := odd_or_two' a
  have y := odd_or_two' b
  have : p=n-2 ∨ q=n-2 := by omega
  rcases this with e|e
  · exact np (e ▸ a)
  exact np (e ▸ b)

theorem allEven :
    (∃ n, BadEven n) ↔ ∃ n t, 6 ≤ n ∧ Even n ∧ Stops step (double n) t ∧ n ≤ t+3 := by
  constructor
  · rintro ⟨n,b,e,no⟩
    have a : 6 ≤ n := by
      have ne : 2+2 ≠ n := no 2 2 (by decide) (by decide)
      obtain ⟨k,h⟩ := e
      omega
    obtain ⟨t,d⟩ := (doubleIff n (by omega)).mpr (by
      rintro ⟨p,q,i,j,z⟩
      exact no p q i j z)
    exact ⟨n,t,a,e,d,doubleBound n t (by omega) d⟩
  rintro ⟨n,t,a,e,d,_⟩
  have no := (doubleIff n (by omega)).mp ⟨t,d⟩
  exact ⟨n,by omega,e,fun p q i j z => no ⟨p,q,i,j,z⟩⟩
end TM101.Row
#print axioms TM101.Row.optimal
#print axioms TM101.Row.modSix
#print axioms TM101.Row.oddRow
#print axioms TM101.Row.allEven
