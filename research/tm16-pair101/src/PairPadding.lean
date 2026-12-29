import PairSerial
/-! For each padding budget B, the *same* decomposable second input
defeats every gap g ≤ B. We can make this input arbitrarily large.
The natural number p ≡ 1 mod (B+2)! is prime. The input is p+3. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM101.Row
open ZeroStart

def spaced (n m g : ℕ) (r : Bits) :=
  view (serial n (pad false g (frame m r)))

theorem spacerTrap (n m g : ℕ) (r : Bits) (hn : 6 ≤ n) (he : n%2=0) (hm : 6 ≤ m)
    (bad : ¬ (g+(m-4)+2).Prime) : ∃ t, Stops step (spaced n m g r) t := by
  unfold spaced frame
  rw [pad_merge]
  exact trap _ _ (true::false::r) hn he (by omega) bad

theorem badGaps (B L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ 3 ≤ p ∧ (p+3)%2 = 0 ∧ HasPair (p+3) ∧
      ∀ g : ℕ, g ≤ B → ¬ (g+(p+3-4)+2).Prime := by
  obtain ⟨p,pr,gt,cong⟩ := Nat.exists_prime_gt_modEq_one (L+2)
    (Nat.factorial_pos (B+2)).ne'
  have parity := odd_or_two' pr
  refine ⟨p,pr,by omega,by omega,by omega,⟨p,3,pr,by decide,rfl⟩,?_⟩
  intro g le h
  have div : g+2 ∣ (B+2).factorial := Nat.dvd_factorial (by omega) (by omega)
  have d : g+2 ∣ p-1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp (cong.symm.of_dvd div)
  apply (Nat.prime_def_lt'.mp h).2 (g+2) (by omega) (by omega)
  rw [show g+(p+3-4)+2=(p-1)+(g+2) by omega]
  exact dvd_add d (dvd_refl _)

/-- Uniform over the earlier row and every finite suffix. In particular one
can choose the previous row to be six, for which a pair is known. -/
theorem noBoundedPadding (B L : ℕ) :
    ∃ m : ℕ, L < m ∧ 6 ≤ m ∧ m%2 = 0 ∧ HasPair m ∧
      ∀ n : ℕ, 6 ≤ n → n%2=0 → ∀ g : ℕ, g ≤ B → ∀ r : Bits,
        ∃ t, Stops step (spaced n m g r) t := by
  obtain ⟨p,_,gt,big,par,ok,h⟩ := badGaps B L
  exact ⟨p+3,by omega,by omega,par,ok,
    fun n hn he g le r => spacerTrap n _ g r hn he (by omega) (h g le)⟩

theorem adaptiveFails (gap : ℕ → ℕ → ℕ) (B : ℕ)
    (cap : ∀ n m, gap n m ≤ B) (L : ℕ) :
    ∃ m : ℕ, L < m ∧ 6 ≤ m ∧ m%2=0 ∧ HasPair 6 ∧ HasPair m ∧
      ∃ t, Stops step (spaced 6 m (gap 6 m) []) t := by
  obtain ⟨m,gt,big,par,ok,h⟩ := noBoundedPadding B L
  exact ⟨m,gt,big,par,⟨3,3,by decide,by decide,rfl⟩,ok,
    h 6 (by decide) (by decide) _ (cap _ _) []⟩

end TM101.Row
#print axioms TM101.Row.noBoundedPadding
#print axioms TM101.Row.adaptiveFails
