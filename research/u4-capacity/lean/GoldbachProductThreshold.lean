import GoldbachProductJoint
import GoldbachProductScarce

/-!
# A counting criterion in terms of the k-th least populated nonzero class
-/

namespace ProductThreshold
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidScale ProductPair ProductScarce ProductProfile ProductJoint PeelRows
  FreeRich PairedAsymptotic EulerBounds

def poor (N k : ℕ) (X Y : Finset ℕ) :=
  (primes N).filter fun p => k ≤ (scarce N k X Y p).card

def rich (N k : ℕ) (X Y : Finset ℕ) :=
  (primes N).filter fun p => (scarce N k X Y p).card < k

theorem by_set {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b i j k : ℕ, 1 ≤ k → 10*(k:ℝ) ≤ log (log N) →
    ∀ B ⊆ poor N k (left C N b i S A) (right C N b j S A),
    (S.card:ℝ) ≤ (MaskStrong.bound C b + 5) * scale N +
      coeff C * CapacityUpper.sizeScale N / E B ^ k + error C * SliceTail.err N := by
  filter_upwards [joint hc,FreeRich.budget,AvoidScale.subset,eventually_ge_atTop 1]
    with N h hw hi hn
  intro D A hs ht S hS b i j k hk hk' B hB
  let X := left C N b i S A
  let Y := right C N b j S A
  have hb : B ⊆ primes N := hB.trans (filter_subset _ _)
  have hb' : B ⊆ N.primesLE := (hb.trans hi).trans (PrimeWindow.nested (FreeComplete.cutoff_le hn))
  have hex (p : ℕ) (hp : p ∈ B) : ∃ T ⊆ scarce N k X Y p, T.card = k :=
    exists_subset_card_eq (mem_filter.mp (hB hp)).2
  choose! R hr using hex
  have hd : distinct B R k := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := hr p hp
    exact ⟨h₁.trans (filter_subset _ _),fun e => (mem_filter.mp (h₁ e)).2.1 rfl,h₂⟩
  obtain ⟨J,K,he,hw'⟩ := assign N X Y (marked B R)
  have hh (p : ℕ) (hp : p ∈ B) (r : ℕ) (hr : r ∈ R p) : (p,r) ∈ J ∪ K := by
    rw [he]
    exact mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hr⟩
  have hc' := h D A hs ht S hS b i j J K B hb k hk' R hd hh
  have hv : toll C N b i j S A J K ≤ 5 * scale N :=
    hw'.trans ((pay hk hr).trans ((sum_le_sum_of_subset_of_nonneg hb'
      (fun p hp _ => hw.1 p hp)).trans hw.2))
  linarith only [hc',hv]

def constant (C : ℝ) (b : ℕ) := MaskStrong.bound C b + 5 + coeff C + error C

theorem positive {C : ℝ} (hc : 0 ≤ C) (b : ℕ) : 0 < constant C b := by
  have := PeelCore.fee_pos hc b
  unfold constant MaskStrong.bound coeff error ProductLimit.allowance ProductCosts.factor
  positivity

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b i j k : ℕ, 1 ≤ k → 10*(k:ℝ) ≤ log (log N) →
    ∀ B ⊆ poor N k (left C N b i S A) (right C N b j S A),
    log N ≤ log (log N) * E B ^ k → (S.card:ℝ) ≤ constant C b * scale N := by
  filter_upwards [by_set hc,ProfileSquares.asymptotics] with N h hN
  intro D A hs ht S hS b i j k hk hk' B hB hlog
  have hl := zero_lt_one.trans_le hN.2.1
  have hll := zero_lt_one.trans_le hN.2.2.1
  have hg : PrimeFamilies.good B := fun _ hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp (hB hp)).1).2
  have he := zero_lt_one.trans_le (MaskCapacity.E_ge hg)
  have h₁ : CapacityUpper.sizeScale N / E B ^ k ≤ scale N := by
    have hn := Nat.cast_pos (α:=ℝ) |>.mpr hN.1
    unfold CapacityUpper.sizeScale scale
    field_simp
    exact hlog
  have h₂ : 0 ≤ coeff C := by unfold coeff ProductCosts.factor; positivity
  have h₃ : 0 ≤ error C := add_nonneg (ProductLimit.nonnegative hc) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left h₁ h₂
  rw [← mul_div_assoc] at h₄
  have h₅ := mul_le_mul_of_nonneg_left (SliceTail.err_le hN.2.1 hN.2.2.1) h₃
  unfold constant
  linarith only [h D A hs ht S hS b i j k hk hk' B hB,h₄,h₅]

end
end ProductThreshold
