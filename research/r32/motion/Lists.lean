import PrimeTest
import Mathlib.Data.Nat.Prime.Factorial
import Data
import Sound
set_option autoImplicit false
set_option maxRecDepth 90000
set_option maxHeartbeats 48000000

namespace OddCert

theorem small : Small primes1163 := by
  have h : primes1163.all (fun p => testP p && decide (p ≤ 1163 ∧ p%2=1)) = true := by decide +kernel
  intro p m
  have e := List.all_eq_true.mp h p m
  rw [Bool.and_eq_true] at e
  have a := of_decide_eq_true e.2
  exact ⟨(test_iff a.1).mp e.1, a⟩


def possible (p : ℕ) : Bool :=
  if p ≤ 124 then testP p else p.gcd (Nat.factorial 124) == 1

theorem poss {p : ℕ} (hp : p.Prime) : possible p = true := by
  unfold possible
  split
  · exact (test_iff (by omega)).mpr hp
  · exact beq_iff_eq.mpr (hp.coprime_iff_not_dvd.mpr (fun g => by have := hp.dvd_factorial.mp g; omega))

def gap (a b : ℕ) : Bool :=
  (List.range (b-a)).all fun i => !possible (a+i)

theorem skipgap {a b p : ℕ} (h : gap a b = true) (hp : p.Prime) (ha : a ≤ p) : b ≤ p := by
  by_contra nl
  have hn := List.all_eq_true.mp h (p-a) (List.mem_range.mpr (by omega))
  simp [Nat.add_sub_of_le ha,poss hp] at hn

def test (d : ℕ) : ℕ → List ℕ → Bool
 | a, [] => gap a (d+1)
 | a, y::ys => gap a y && test d (y+1) ys

theorem complete {d : ℕ} {ps : List ℕ} (e : test d 3 ps = true) : Has d ps := by
  intro p hp h h3
  generalize he : 3 = k at e h3
  clear he
  induction ps generalizing k with
  | nil =>
    rw [test] at e
    have := skipgap e hp h3
    omega
  | cons y ys ih =>
    rw [test, Bool.and_eq_true] at e
    have l := skipgap e.1 hp h3
    by_cases hz : p = y
    · simp [hz]
    exact List.mem_cons_of_mem _ (ih (y+1) e.2 (by omega))

theorem all569 : Has 569 primes569 := complete (by decide +kernel)
theorem all5000 : Has 5000 primes5000 := complete (by decide +kernel)
theorem all10000 : Has 10000 primes10000 := complete (by decide +kernel)
theorem all13500 : Has 13500 primes13500 := complete (by decide +kernel)
end OddCert
#print axioms OddCert.all13500
