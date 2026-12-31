import GoldbachProductThreshold

/-!
# How many primes have fewer than k scarce nonzero classes on both surviving sides?
-/

namespace ProductRich
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidScale PrimeFamilies EulerBounds ProductPair ProductThreshold PairedAsymptotic

theorem partition (N k : ℕ) (X Y : Finset ℕ) :
    E (poor N k X Y) * E (rich N k X Y) = E (primes N) := by
  have hi : rich N k X Y ⊆ primes N := filter_subset _ _
  have he : poor N k X Y = primes N \ rich N k X Y := by
    ext p
    simp only [poor,rich,mem_filter,Finset.mem_sdiff]
    grind
  rw [he,E,E,E]
  exact prod_sdiff hi

theorem necessary {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b : ℕ, constant C b * scale N < S.card →
    ∀ i j k : ℕ, 1 ≤ k → 10*(k:ℝ) ≤ log (log N) →
    log (log N) * E (primes N) ^ k <
      log N * E (rich N k (left C N b i S A) (right C N b j S A)) ^ k := by
  filter_upwards [sharp hc] with N h
  intro D A hs ht S hS b hb i j k hk hk'
  let X := left C N b i S A
  let Y := right C N b j S A
  have he : log (log N) * E (poor N k X Y)^k < log N :=
    lt_of_not_ge (fun he => hb.not_ge (h D A hs ht S hS b i j k hk hk' _ (Subset.refl _) he))
  have hh := MaskCapacity.E_ge (show good (rich N k X Y) from fun _ hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)
  have hf := mul_lt_mul_of_pos_right he (pow_pos (zero_lt_one.trans_le hh) k)
  rw [mul_assoc,← mul_pow,partition] at hf
  exact hf

theorem algebra {L l e r : ℝ} {k : ℕ} (hL : 0 < L) (hl : 0 < l) (he : L/(128*l) ≤ e)
    (hk : 1 ≤ k) (_hr : 0 ≤ r) (h : l * e^k < L * (16 * (1+log (r+1)))^k) :
    (L/l)^(k-1) < (2048*(1+log (r+1)))^k := by
  have h₁ := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he k) hl.le).trans_lt h
  have heq : L/(128*l) = L/l / 128 := by ring
  rw [heq,div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),
    mul_assoc,← mul_pow] at h₁
  have h₂ : l * (L/l)^k = L * (L/l)^(k-1) := by
    rw [show (L/l)^k = (L/l) * (L/l)^(k-1) by rw [← pow_succ',Nat.sub_add_cancel hk]]
    field_simp
  rw [h₂,show 16 * (1+log (r+1)) * 128 = 2048*(1+log (r+1)) by ring] at h₁
  exact lt_of_mul_lt_mul_left h₁ hL.le

theorem count {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b : ℕ, constant C b * scale N < S.card →
    ∀ i j k : ℕ, 1 ≤ k → 10*(k:ℝ) ≤ log (log N) →
    let B := rich N k (left C N b i S A) (right C N b j S A)
    (log N / log (log N))^(k-1) < (2048*(1 + log ((B.card:ℝ)+1)))^k := by
  filter_upwards [necessary hc,ProfileSquares.asymptotics] with N h hN
  intro D A hs ht S hS b hb i j k hk hk' B
  have hl := zero_lt_one.trans_le hN.2.1
  have hll := zero_lt_one.trans_le hN.2.2.1
  have h₀ := (ProductLevels.size hN.2.2.1 hN.2.2.2.1).2.2.2.1
  have hg : good B := fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have he := PeelPrice.product hg (by omega : 1 ≤ B.card+1) (Nat.le_succ _)
  rw [Nat.cast_add,Nat.cast_one] at he
  exact algebra hl hll h₀ hk (Nat.cast_nonneg _) ((h D A hs ht S hS b hb i j k hk hk').trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (MaskCapacity.E_ge hg)) he k) hl.le))

end
end ProductRich
