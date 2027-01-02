import GoldbachBeaconTransfer

/-!
# Controlling the discarded additions with just the principal tests

This is the argument of WeightedCore.outside and outside_weight from
GoldbachCertificates with the prime-modulus assumption isolated.
-/

namespace BeaconTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanFactor

theorem outside {N : ℕ} {C U : ℝ} {D A : Finset ℕ}
    (hs : SwapAveraging.Shape N D A) (ht : Pass C N D A)
    (h₁ : lower U N ≤ Real.sqrt N) (hl : 1 ≤ Real.log N)
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    ((A \ core U N A).card:ℝ) ≤ lower U N * (tolerance C N + 1) := by
  have ha := hs.2.1
  have hd : ∀ d ∈ D, d.Prime := fun d h => (hs.1 d h).1
  have he := hs.2.2.1
  let y := ⌊lower U N⌋₊
  let s := y.primesLE
  let f := fun p => A.filter (fun a => p ∣ a)
  have cover : A ⊆ core U N A ∪ s.biUnion f := by
    intro n h
    obtain ⟨h₂',h₃,h₄⟩ := ha n h
    by_cases hy : lower U N < n.minFac
    · exact mem_union_left _ (mem_core.mpr ⟨h,central_of_large_minFac h₂' h₃ h₄ hb hy⟩)
    · have hp : n.minFac ∈ s :=
        Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_gt hy),Nat.minFac_prime (by omega)⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,hp,mem_filter.mpr ⟨h,Nat.minFac_dvd _⟩⟩)
  have hlow : 0 ≤ lower U N := by
    have : 0 < Real.log N := by linarith
    unfold lower smoothScale
    positivity
  have hy : (y:ℝ) ≤ lower U N := Nat.floor_le hlow
  have hcard : s.card ≤ y := by
    have hsub : s ⊆ Icc 1 y := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card hsub
  have hsum : (∑ p ∈ s, ((f p).card : ℝ)) ≤ lower U N * (tolerance C N + 1) := by
    calc
      _ ≤ ∑ _p ∈ s, (tolerance C N + 1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
        have hle' : (p:ℝ) ≤ y := by exact_mod_cast hle
        exact prime_fiber hp' (hle'.trans (hy.trans h₁)) hd he ht
      _ = (s.card:ℝ) * (tolerance C N + 1) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((show (s.card:ℝ) ≤ y by exact_mod_cast hcard).trans hy)
          (by have : 0 < Real.log N := by linarith
              unfold tolerance; positivity)
  have hsub : A \ core U N A ⊆ s.biUnion f := by
    intro a h
    obtain ⟨ha,hc⟩ := mem_sdiff.mp h
    exact (mem_union.mp (cover ha)).resolve_left hc
  have hh := (card_le_card hsub).trans card_biUnion_le
  exact le_trans (by exact_mod_cast hh : ((A \ core U N A).card:ℝ) ≤
    ∑ p ∈ s, ((f p).card : ℝ)) hsum

theorem outside_weight {N Q : ℕ} {C U : ℝ} {D A : Finset ℕ} (k : Kernel Q)
    (hs : SwapAveraging.Shape N D A) (ht : Pass C N D A)
    (h₁ : lower U N ≤ Real.sqrt N) (hl : 1 ≤ Real.log N)
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    ∑ n ∈ A \ core U N A, k.weight n ≤ Real.sqrt (lower U N * (tolerance C N + 1) *
      ∑ n ∈ range N, (k.weight n)^2) := by
  let S := A \ core U N A
  have hsub : S ⊆ range N := by
    intro n hn
    exact mem_range.mpr (hs.2.1 n (mem_sdiff.mp hn).1).2.1
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) k.weight
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  apply Real.le_sqrt_of_sq_le
  refine hh.trans ?_
  have hsize := outside hs ht h₁ hl hb
  exact mul_le_mul hsize (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hsize)

end
end BeaconTail
