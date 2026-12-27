import Mathlib.Data.Nat.Prime.Factorial
set_option autoImplicit false

namespace OddCert
def testP (p : ℕ) : Bool :=
  if p ≤ 35 then decide (Nat.Prime p) else p.gcd (Nat.factorial 35) == 1

theorem test_iff {p : ℕ} (bound : p ≤ 1163) : testP p = true ↔ p.Prime := by
  unfold testP
  split
  · exact decide_eq_true_iff
  rename_i big
  rw [beq_iff_eq]
  constructor
  · intro c
    by_contra no
    have h := Nat.minFac_sq_le_self (by omega : 0 < p) no
    have u : p.minFac ≤ 35 := by
      by_contra hn
      have := Nat.mul_self_le_mul_self (show 36 ≤ p.minFac by omega)
      rw [sq] at h
      omega
    have a := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) u)
    rw [c] at a
    have := Nat.eq_one_of_dvd_one a
    have := Nat.minFac_prime (by omega : p ≠ 1)
    have := this.two_le
    omega
  · exact fun h => h.coprime_iff_not_dvd.mpr (fun f => by have := h.dvd_factorial.mp f; omega)

end OddCert
