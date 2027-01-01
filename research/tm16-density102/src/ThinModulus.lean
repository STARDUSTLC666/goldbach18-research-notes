import Mathlib
/-! An elementary sieve modulus from dyadic blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM102.Thin
open Finset

theorem dyadic (f : ℕ → ℕ) (v k : ℕ)
    (eq : ∀ i, i < 2^k → (i+1)*f i = v) :
    k*v ≤ 2*∑ i ∈ range (2^k), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.mul_two] at eq ⊢
    have prev := ih (fun i hi => eq i (by omega))
    have pos : 0 < 2^k := by positivity
    have step : v ≤ 2*∑ i ∈ range (2^k), f (2^k+i) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [← Nat.mul_assoc,Finset.mul_sum]
      calc
        _ = ∑ _i ∈ range (2^k), v := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => by
          have il := mem_range.mp hi
          rw [← eq (2^k+i) (by omega)]
          exact Nat.mul_le_mul_right _ (by omega)
    rw [Finset.sum_range_add,Nat.succ_mul]
    omega

/-- Taking m to be a square factorial makes d divide m/d throughout. -/
theorem modulus (C : ℕ) : ∃ m : ℕ, 0 < m ∧ C*m.totient ≤ m := by
  let n := 2^(2*C)
  let m := n.factorial * n.factorial
  have mp : 0 < m := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have dd : ∀ i, i < n → (i+1) ∣ m ∧ (i+1)*(i+1) ∣ m := by
    intro i hi
    have d := Nat.dvd_factorial (Nat.succ_pos i) hi
    exact ⟨dvd_mul_of_dvd_left d _,Nat.mul_dvd_mul d d⟩
  let f := fun i => m / (i+1)
  have keys : ∀ i, i<n → f i * (i+1) = m :=
    fun i h => Nat.div_mul_cancel (dd i h).1
  have inc : (range n).image f ⊆ m.divisors := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact Nat.mem_divisors.mpr ⟨⟨i+1,(keys i (mem_range.mp hi)).symm⟩,mp.ne'⟩
  have inj : Set.InjOn f (range n) := by
    intro i hi j hj he
    have hi' := keys i (mem_range.mp hi)
    have hj' := keys j (mem_range.mp hj)
    have d : f i ∣ m := ⟨_,hi'.symm⟩
    have pos : 0 < f i := Nat.pos_of_dvd_of_pos d mp
    rw [← he] at hj'
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left pos (hi'.trans hj'.symm))
  have tot : ∑ i ∈ range n, (f i).totient ≤ m := by
    have h := sum_le_sum_of_subset (f:=Nat.totient) inc
    rwa [Nat.sum_totient,Finset.sum_image inj] at h
  have bound := dyadic (fun i => (f i).totient) m.totient (2*C) (by
    intro i hi
    have e := dd i hi
    have d : i+1 ∣ f i := (Nat.dvd_div_iff_mul_dvd e.1).mpr e.2
    rw [← Nat.totient_mul_of_dvd d,Nat.mul_comm,keys i hi])
  rw [Nat.mul_assoc] at bound
  change 2*(C*m.totient) ≤ 2*∑ i ∈ range n, (f i).totient at bound
  exact ⟨m,mp,by omega⟩

end TM102.Thin
#print axioms TM102.Thin.modulus
