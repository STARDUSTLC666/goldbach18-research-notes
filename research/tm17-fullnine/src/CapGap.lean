import Mathlib.NumberTheory.LSeries.PrimesInAP
/-! A prime followed by an arbitrarily long block of composites.
The integer two below it is also composite but has no small factor. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cap

structure Gap (p b : ℕ) : Prop where
  large : b+15 < p
  prime : p.Prime
  congruent : ∀ d, 1 ≤ d → d ≤ b+10 → d ∣ p-1
  successors : ∀ i, 1 ≤ i → i ≤ b+9 → ¬(p+i).Prime
  previous : ¬(p-2).Prime
  rough : ∀ d, 2 ≤ d → d ≤ b+10 → ¬d ∣ p-2

/-- Take m=4(b+10)!, and p ≡ m+1 mod m(m−1). -/
theorem bigGap (b limit : ℕ) : ∃ p, limit < p ∧ Gap p b := by
  let m := 4*(b+10).factorial
  have pos := Nat.factorial_pos (b+10)
  have ge : 4 ≤ m := by unfold m;omega
  have odd : Odd (m-1) := ⟨2*(b+10).factorial-1,by unfold m;omega⟩
  have cop : (m+1).Coprime (m*(m-1)) := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left m
    · rw [show m+1=(m-1)+2 by omega,Nat.coprime_self_add_left]
      exact Nat.coprime_two_left.mpr odd
  obtain ⟨p,gt,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (m+b+limit+18)
    (Nat.mul_ne_zero (by omega) (by omega)) cop
  have dd : m*(m-1) ∣ p-(m+1) :=
    (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have dm : m ∣ p-1 := by
    rw [show p-1=(p-(m+1))+m by omega]
    exact Nat.dvd_add (dvd_trans (dvd_mul_right m (m-1)) dd) (dvd_refl _)
  have dn : m-1 ∣ p-2 := by
    rw [show p-2=(p-(m+1))+(m-1) by omega]
    exact Nat.dvd_add (dvd_trans (dvd_mul_left (m-1) m) dd) (dvd_refl _)
  have hits : ∀ d, 1 ≤ d → d ≤ b+10 → d ∣ p-1 := by
    intro d lo hi
    exact dvd_trans (dvd_trans (Nat.dvd_factorial lo hi)
      (dvd_mul_left (b+10).factorial 4)) dm
  refine ⟨p,by omega,by omega,hp,hits,?_,?_,?_⟩
  · intro i lo hi yes
    apply (Nat.prime_def_lt'.mp yes).2 (i+1) (by omega) (by omega)
    rw [show p+i=(p-1)+(i+1) by omega]
    exact Nat.dvd_add (hits _ (by omega) (by omega)) (dvd_refl _)
  · intro yes
    exact (Nat.prime_def_lt'.mp yes).2 (m-1) (by omega) (by omega) dn
  · intro d lo hi bad
    have one := Nat.dvd_sub (hits d (by omega) hi) bad
    rw [show p-1-(p-2)=1 by omega,Nat.dvd_one] at one
    omega

end TM17.Cap
#print axioms TM17.Cap.bigGap
