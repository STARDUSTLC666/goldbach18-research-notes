import GoldbachQuotaScale
import GoldbachQuotaTrack

/-!
# Limit the contribution of each smaller prime with a free row threshold
-/

namespace QuotaRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale

def row (S : Finset ℕ) (p : ℕ) := S.filter fun x => x.minFac = p
def limit (C : ℝ) (N : ℕ) := ⌊tolerance C N + 1⌋₊

def costAt (C : ℝ) (N : ℕ) (p : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  (limit C N:ℝ)*t + ∑ x ∈ row S p, max 0 (f x - t)

def charge (C : ℝ) (N : ℕ) (S : Finset ℕ) (f τ : ℕ → ℝ) :=
  ∑ p ∈ primes (sqrt N), costAt C N p S f (τ p)

def cap (C : ℝ) (N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ primes (sqrt N), min (limit C N:ℝ) (∑ x ∈ row S p, f x)

variable {C : ℝ} {N p : ℕ} {A D S V : Finset ℕ} {f τ : ℕ → ℝ} {t : ℝ}

theorem index (hs : Shape N D A) (ha : V ⊆ A) :
    ∀ x ∈ V, x.minFac ∈ primes (sqrt N) := by
  intro x hx
  obtain ⟨hu,hv,hn⟩ := hs.2.1 _ (ha hx)
  exact (mem_primes (sqrt_nonneg _)).mpr
    ⟨le_sqrt_of_sq_le (by exact_mod_cast (Nat.minFac_sq_le_self (by omega) hn).trans hv.le),
      Nat.minFac_prime (by omega)⟩

theorem card_row (hs : Shape N D A) (ht : Tests C N D A) (ha : V ⊆ A)
    (hp : p ∈ primes (sqrt N)) : (row V p).card ≤ limit C N := by
  obtain ⟨hl,hh⟩ := (mem_primes (sqrt_nonneg _)).mp hp
  exact Nat.le_floor (FanLoad.small hs (pass ht) ha hh hl)

theorem local_sum (hv : V ⊆ S) (hn : (row V p).card ≤ limit C N)
    (ht : 0 ≤ t) (f : ℕ → ℝ) :
    ∑ x ∈ row V p, f x ≤ costAt C N p S f t := by
  have h : ∀ x ∈ row V p, f x ≤ t + max 0 (f x-t) :=
    fun _ _ => sub_le_iff_le_add'.mp (le_max_right _ _)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht)
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hv)
      (fun _ _ _ => le_max_left _ _))

theorem estimate (hs : Shape N D A) (ht : Tests C N D A) (ha : V ⊆ A)
    (hv : V ⊆ S) (f : ℕ → ℝ) (hτ : ∀ p, 0 ≤ τ p) :
    ∑ x ∈ V, f x ≤ charge C N S f τ := by
  rw [← sum_fiberwise_of_maps_to (index hs ha) f]
  exact sum_le_sum (fun p hp => local_sum hv (card_row hs ht ha hp) (hτ p) f)

theorem capped (hs : Shape N D A) (ht : Tests C N D A) (ha : V ⊆ A)
    (hv : V ⊆ S) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    ∑ x ∈ V, f x ≤ cap C N S f := by
  rw [← sum_fiberwise_of_maps_to (index hs ha) f]
  refine sum_le_sum ?_
  intro p hp
  refine le_min ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hv) (fun x _ _ => hf x))
  have h := sum_le_sum (s:=row V p) (fun x _ => hu x)
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (Nat.cast_le.mpr (card_row hs ht ha hp))

theorem cap_le (C : ℝ) (N : ℕ) (S : Finset ℕ) (hf : ∀ x, 0 ≤ f x) :
    cap C N S f ≤ ∑ x ∈ S, f x := by
  refine (sum_le_sum (s:=primes (sqrt N)) (fun p _ =>
    min_le_right (limit C N:ℝ) (∑ x ∈ row S p, f x))).trans ?_
  unfold row
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hf x)

end
end QuotaRows
