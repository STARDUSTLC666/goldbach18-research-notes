import GoldbachMassRows

/-!
# Many large second primes for most elements at each first prime
-/

namespace MassCells
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open MassRows MassWindow BranchPacking BranchTable BranchPrune FreeRich FreeCoverage
  PairedAsymptotic MaskCapacity
open MarkedUniform (levelZ)

theorem lower {N p q : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hp : p.Prime) (hq : q.Prime) : quota N p q ≤ target N p q := by
  have h₁ : 0 ≤ scale N := MarkedUniform.scale_nonneg _
  have h₂ := zero_lt_one.trans_le hl
  have h₃ := base_nonneg hl
  have h₄ : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  have h₅ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₆ : 0 ≤ scale N / log N * (log q / q) :=
    mul_nonneg (by positivity) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [target,demand,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one,
    div_eq_mul_inv _ ((p:ℝ) - 1),quota,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (div_le_self h₃ hll) (by positivity)).trans
      (le_add_of_nonneg_right h₆)) (by positivity)

theorem extend {N k p n : ℕ} {S : Finset ℕ}
    (he : Even N) (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) (hp : p ∈ primes N) :
    extensions N k p (row p S (n % p)) ⊆ nextPrimes N S p n := by
  intro q hq
  obtain ⟨hq,_,hd,hd',ha⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hq,fun h => hd' (h ▸ dvd_refl _),
    fun h => hd (h.symm ▸ even_iff_two_dvd.mp he),?_⟩
  have hrow : row p S (n % p) = population S p n := by
    ext x
    simp only [row,population,mem_filter]
    rfl
  rw [hrow] at ha
  intro z hz
  exact (lower hl hll (prime hp) (prime hq)).trans_lt (ha z hz)

theorem unit {N p n : ℕ} {S : Finset ℕ} (hs : rough (levelZ N) S)
    (hp : p ∈ primes N) (hn : n ∈ S) : p.Coprime (n % p) := by
  have hx : ExplicitCertificates.cutoff N ≤ levelZ N := by
    unfold levelZ
    exact le_self_pow₀ ((prime hp).pos.trans_le (Nat.mem_primesLE.mp hp).1) (by decide)
  have hu := (prime hp).coprime_iff_not_dvd.mpr
    (hs n hn p (PrimeWindow.nested hx hp))
  unfold Nat.Coprime at *
  rw [Nat.gcd_comm,← Nat.gcd_rec]
  exact hu

def typical (N k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ primes N, 2*(bad N k p S).card < S.card ∧
    ∀ n ∈ S \ bad N k p S,
      (log N)^k < ((extensions N k p (row p S (n % p))).card:ℝ) ∧
        extensions N k p (row p S (n % p)) ⊆ nextPrimes N S p n

def limit (C : ℝ) (k : ℕ) : ℝ := 2*(MassRows.cost C k + 440)

theorem most {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → rough (levelZ N) S →
    ∀ k : ℕ, limit C k * scale N < S.card → typical N k S := by
  filter_upwards [MassRows.exceptional hc,ClassParameters.levels,ProfileSquares.asymptotics]
    with N hx hv h
  intro he D A hs ht S hS hr k hh p hp
  have hl := (Nat.mem_primesLE.mp hp).1.trans (size hv.1 hv.2.1)
  have h₁ := hx he p (prime hp).pos (hl.trans (le_self_pow₀
    ((prime hp).pos.trans_le hl) (by decide))) D A hs ht S hS hr k
  constructor
  · have h₂ : 2*((bad N k p S).card:ℝ) < S.card := by
      unfold limit at hh
      linarith only [h₁,hh]
    exact_mod_cast h₂
  intro n hn
  obtain ⟨hn,hnot⟩ := mem_sdiff.mp hn
  refine ⟨lt_of_not_ge fun h' => hnot (mem_filter.mpr ⟨hn,unit hr hp hn,h'⟩),
    extend he h.2.1 h.2.2.1 hp⟩

end
end MassCells
