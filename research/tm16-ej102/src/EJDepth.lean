import EJMany
/-! Explicit depth obstructions on even rows and positive control examples. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
namespace TM102.EJ

def Misses (r n : ℕ) := ∀ i, i < r → ¬(n-top (pick n) i).Prime

/-- At any finite depth, arbitrarily long consecutive runs of even rows
have no prime complement among the top candidates. -/
theorem deep (a k r : ℕ) :
    ∃ n, a < n ∧ Valid n ∧ ∀ j, j ≤ k → Misses r (n+2*j) := by
  obtain ⟨n,p,lo,_,_,wall⟩ := manyCorridor (a+6) 2 (2*k+1) r top
    (fun x i _ => topLe x i)
  let e := n+n%2
  have e1 : e%2=0 := by unfold e;omega
  have e2 : n ≤ e ∧ e ≤ n+1 := by unfold e;omega
  refine ⟨e,by omega,⟨by omega,e1⟩,?_⟩
  intro j hj i hi
  obtain ⟨same,all⟩ := wall (e+2*j) (by omega) (by omega)
  rw [same]
  exact (all i hi).2

/-- If every even row has a representation, the number of failed left
primes before the first successful one must still be unbounded. -/
theorem conditionalDepth
    (goldbach : ∀ n, Valid n → ZeroStart.HasPair n) (a k r : ℕ) :
    ∃ n, a < n ∧ Valid n ∧ ∀ j, j ≤ k →
      Misses r (n+2*j) ∧ ZeroStart.HasPair (n+2*j) := by
  obtain ⟨n,lo,h,all⟩ := deep a k r
  obtain ⟨big,par⟩ := h
  exact ⟨n,lo,⟨big,par⟩,fun j hj =>
    ⟨all j hj,goldbach _ ⟨by omega,by omega⟩⟩⟩

def Test (n r a b : ℕ) : Prop :=
  (∀ i : Fin r, ¬ (n-top (pick n) i.val).Prime) ∧
  top (pick n) r=a ∧ a.Prime ∧ b.Prime ∧ n=a+b

theorem test98 : Test 98 2 79 19 := by unfold Test;decide +kernel
theorem test308 : Test 308 3 277 31 := by unfold Test;decide +kernel
theorem test488 : Test 488 4 457 31 := by unfold Test;decide +kernel

end TM102.EJ
#print axioms TM102.EJ.deep
#print axioms TM102.EJ.conditionalDepth
#print axioms TM102.EJ.test98
#print axioms TM102.EJ.test308
#print axioms TM102.EJ.test488
