import EJArithmetic
/-! Arbitrarily wide obstructions to repairs restricted to bounded right operands.
This arithmetic statement only assumes a bound on forward jumps and a
condition on the next observed row, irrespective of hidden control. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ

theorem covered {m d : ℕ} (lo : 2 ≤ d) (hi : d ≤ m) :
    ¬ (m.factorial+d).Prime := by
  have pos := Nat.factorial_pos m
  intro pr
  exact (Nat.prime_def_lt'.mp pr).2 d lo (by omega)
    (Nat.dvd_add (Nat.dvd_factorial (by omega) hi) (dvd_refl _))

/-- A fixed left prime can be the largest usable prime throughout
an interval with any prescribed starting complement q and width k. -/
theorem plateau (a q k : ℕ) (lo : 2 ≤ q) :
    ∃ p, a < p ∧ 3 ≤ p ∧ p.Prime ∧
      ∀ d, q ≤ d → d ≤ q+k → pick (p+d)=p ∧ rest (p+d)=d := by
  obtain ⟨u,le,up⟩ := Nat.exists_infinite_primes (a+3)
  let m := u+q+k
  let p := pick (m.factorial+3)
  have mf := Nat.self_le_factorial m
  have um : u ≤ m := by unfold m;omega
  have lower : u ≤ p := maximal up (by omega)
  have prime : p.Prime :=
    Nat.findGreatest_spec (P:=Nat.Prime) (show u ≤ m.factorial+3-2 by omega) up
  have upper : p ≤ m.factorial+3-2 := Nat.findGreatest_le _
  refine ⟨p,by omega,by omega,prime,?_⟩
  intro d hd hu
  have fp : (pick (p+d)).Prime :=
    Nat.findGreatest_spec (P:=Nat.Prime) (show p ≤ p+d-2 by omega) prime
  have fu : pick (p+d) ≤ p+d-2 := Nat.findGreatest_le _
  have fl : p ≤ pick (p+d) := maximal prime (by omega)
  have fq : pick (p+d) ≤ m.factorial+3-2 := by
    by_contra neg
    let b := pick (p+d)-m.factorial
    have bl : 2 ≤ b := by unfold b;omega
    have bu : b ≤ m := by
      have : q+k ≤ m := by unfold m;omega
      unfold b;omega
    have eq : pick (p+d)=m.factorial+b := by unfold b;omega
    exact covered bl bu (by rw [←eq];exact fp)
  have fb : pick (p+d) ≤ p := maximal fp fq
  have eq : pick (p+d)=p := by omega
  exact ⟨eq,by unfold rest;omega⟩

/-- Consequently, every prescribed odd composite d causes genuine resets
in arbitrarily large rows. -/
theorem prescribed (a d : ℕ) (lo : 3 ≤ d) (odd : d%2=1) (np : ¬d.Prime) :
    ∃ n, a < n ∧ Valid n ∧ rest n=d ∧ rowNext n=d+1 := by
  obtain ⟨p,lp,pl,pp,flat⟩ := plateau a d 0 (by omega)
  have e := (flat d (by omega) (by omega)).2
  have op := pp.eq_two_or_odd
  exact ⟨p+d,by omega,⟨by omega,by omega⟩,e,by rw [rowNext,e,ite_eq_right np]⟩

/-- Above any cutoff, an arbitrarily long interval of consecutive rows
has the same first prime p and only composite right operands above b. -/
theorem corridor (a b k : ℕ) :
    ∃ n p, a < n ∧ Valid n ∧ 3 ≤ p ∧ p.Prime ∧
      ∀ j, n ≤ j → j ≤ n+k →
      pick j=p ∧ b < rest j ∧ ¬(rest j).Prime ∧ rowNext j < j := by
  let m := b+k+3
  let q := m.factorial+3
  have ml : 3 ≤ m := by unfold m;omega
  have mf := Nat.self_le_factorial m
  have ql : 3 ≤ q := by unfold q;omega
  have qg : b < q := by
    have : b ≤ m := by unfold m;omega
    unfold q;omega
  have me : m.factorial%2=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by omega) (by omega))
  have qo : q%2=1 := by unfold q;omega
  obtain ⟨p,lp,pl,pp,flat⟩ := plateau a q k (by omega)
  have op := pp.eq_two_or_odd
  refine ⟨p+q,p,by omega,⟨by omega,by omega⟩,pl,pp,?_⟩
  intro j hj hu
  have eq : p+(j-p)=j := by omega
  have f := flat (j-p) (by omega) (by omega)
  rw [eq] at f
  have np : ¬(rest j).Prime := by
    let d := rest j-m.factorial
    have dl : 2 ≤ d := by unfold d;unfold q at hj;omega
    have du : d ≤ m := by
      have : k+3 ≤ m := by unfold m;omega
      unfold d;unfold q at hu;omega
    have eqd : rest j=m.factorial+d := by unfold d;unfold q at hj;omega
    rw [eqd]
    exact covered dl du
  exact ⟨f.1,by omega,np,by rw [rowNext,ite_eq_right np];omega⟩

/-- Any sequence with bounded forward jumps that never advances at
a composite first complement above b stays bounded. The sequence may
depend on the entire tape and past runs. No parity hypothesis is needed. -/
theorem barrier (s : ℕ → ℕ) (b k : ℕ)
    (move : ∀ i, s (i+1) ≤ s i+k)
    (miss : ∀ i, b < rest (s i) → ¬(rest (s i)).Prime → s (i+1) ≤ s i) :
    ∃ bound, ∀ i, s i ≤ bound := by
  obtain ⟨n,p,lo,_,_,_,wall⟩ := corridor (s 0) b k
  refine ⟨n+k,?_⟩
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases le : n ≤ s i
    · obtain ⟨_,large,np,_⟩ := wall (s i) le ih
      exact (miss i large np).trans ih
    · have := move i
      omega

theorem necessary (s : ℕ → ℕ) (k : ℕ) (move : ∀ i, s (i+1) ≤ s i+k)
    (search : ∀ bound, ∃ i, bound < s i) (b : ℕ) :
    ∃ i, b < rest (s i) ∧ ¬(rest (s i)).Prime ∧ s i < s (i+1) := by
  by_contra! no
  obtain ⟨lim,h⟩ := barrier s b k move no
  obtain ⟨i,e⟩ := search lim
  exact (not_lt_of_ge (h i)) e

end TM102.EJ
#print axioms TM102.EJ.prescribed
#print axioms TM102.EJ.corridor
#print axioms TM102.EJ.necessary
