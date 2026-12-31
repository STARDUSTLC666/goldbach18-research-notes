import GoldbachBalanceCoverage

/-!
# The sieve on primes between a power of the logarithm and the previous cutoff
-/

namespace RareRange
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies ExplicitCertificates BalanceLevels BalanceMask ProductWeights
  EulerBounds FactorLoss AvoidRows

def bottom (N k : ℕ) := (log N)^(k+4)
def band (N k : ℕ) := (cutoff N).primesLE \ (⌊bottom N k⌋₊).primesLE
def fee (k : ℕ) : ℝ := 16384 * ((k:ℝ)+5)

theorem primes (N k : ℕ) : good (band N k) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2

theorem big {N : ℕ} (h : Ready N) (k : ℕ) : 3 ≤ bottom N k := by
  have he : 3 ≤ log N := by linarith only [h.hll,h.hL]
  exact he.trans (le_self_pow₀ h.hl (by omega))

theorem lower (N k : ℕ) : ∀ p ∈ band N k, bottom N k ≤ p := by
  intro p hp
  exact le_of_not_ge fun e => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr
    ⟨Nat.le_floor e,primes _ _ _ hp⟩)

theorem length {b : ℕ} {P : Finset ℕ} (hi : P ⊆ b.primesLE) : P.card ≤ b := by
  have he : P ⊆ Icc 1 b := fun _ hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (hi hp)).2.pos,(Nat.mem_primesLE.mp (hi hp)).1⟩
  simpa using card_le_card he

theorem valid (N k : ℕ) : ProductWeights.valid (band N k) zeros := by
  exact ⟨primes _ _,fun _ h => singleton_subset_iff.mpr (mem_range.mpr (primes _ _ _ h).pos)⟩

theorem share_bound {N : ℕ} (h : Ready N) (k : ℕ) :
    1/2 ≤ share (band N k) zeros (sieveLevel N) := by
  obtain ⟨ht,h₁,hz,_⟩ := sizes h
  apply half (valid N k) hz
  have he : load (band N k) zeros = W (band N k) := by
    simp only [load,W,freq,zeros,card_singleton,Nat.cast_one,div_eq_mul_inv,one_mul]
  rw [he,sieveLevel,Nat.cast_pow,log_pow]
  push_cast
  linarith only [PeelPrice.weighted (primes N k) ht.le (length sdiff_subset),h₁]

theorem periods {N : ℕ} (h : Ready N) :
    ((sieveLevel N ^ 2:ℕ):ℝ)^4 ≤ N := by
  have hx := ExplicitCertificates.level h.hn
  have ht : (1:ℝ) ≤ cutoff N := by exact_mod_cast (sizes h).1.le
  unfold sieveLevel
  push_cast at hx ⊢
  simp only [← pow_mul] at hx ⊢
  exact (pow_le_pow_right₀ ht (by decide : 8*2*4 ≤ 16*2*8)).trans
    (hx.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast h.hn))))

theorem density_bound {N : ℕ} (h : Ready N) (k : ℕ) :
    density (band N k) zeros ≤ fee k * log (log N) / log N := by
  let R := (cutoff N).primesLE ∩ (⌊bottom N k⌋₊).primesLE
  have h₀ : 1 ≤ ⌊bottom N k⌋₊ := Nat.le_floor (by push_cast; linarith only [big h k] : ((1:ℕ):ℝ) ≤ bottom N k)
  have hp : 0 < (⌊bottom N k⌋₊:ℝ) := Nat.cast_pos.mpr h₀
  have hn : 0 ≤ bottom N k := by linarith only [big h k]
  have he : E R ≤ 16 * (1 + log ⌊bottom N k⌋₊) :=
    PeelPrice.product (fun _ h' => (Nat.mem_primesLE.mp (mem_inter.mp h').1).2)
      h₀ (length inter_subset_right)
  have h₁ := Real.log_le_log hp (Nat.floor_le hn)
  rw [bottom,Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at h₁
  have h₂ : density (band N k) zeros * E (band N k) = 1 := by
    have hv : DeficitMass.valid ∅ zeros := by simp [DeficitMass.valid]
    have ha := DeficitDensity.exact_density (primes N k) (empty_subset _) hv
    have hb : ProductProfile.blocked ∅ zeros = zeros := by
      funext p; simp [ProductProfile.blocked,zeros]
    simpa [hb,DeficitDensity.remaining] using ha
  have h₃ : E (cutoff N).primesLE = E (band N k) * E R := by
    have ht : (cutoff N).primesLE \ R = band N k := by ext; simp [R,band]
    rw [← ht,E,E,E,prod_sdiff (show R ⊆ (cutoff N).primesLE from inter_subset_left)]
  have ht := (ProductLevels.size h.hll h.hL).2.2.1.trans (EulerBounds.lower (sizes h).1.le)
  have h₄ := mul_le_mul_of_nonneg_left ht (ProductCount.density_nonneg (valid N k))
  rw [h₃,← mul_assoc,h₂,one_mul] at h₄
  rw [le_div_iff₀ (zero_lt_one.trans_le h.hl),fee]
  unfold bottom at he
  linarith only [he,h₁,h₄,h.hll]

end
end RareRange
