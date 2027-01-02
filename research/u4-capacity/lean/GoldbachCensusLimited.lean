import GoldbachCensusBulk
import GoldbachCensusScreen

/-!
# Why residual row bounds control every principal character
-/

namespace CensusLimited
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusSelect CensusScale CensusScreen CensusBulk
open FanPool FanFactor WholeEnergy

variable {C : ℝ} {N q p : ℕ} {U D A : Finset ℕ}

theorem limited_sub (ha : limited C N A) (hu : U ⊆ A) : limited C N U := by
  intro q hp hr
  exact (card_le_card (filter_subset_filter _ hu)).trans (ha q hp hr)

theorem far (h : FanGlobal.Ready (a C) N) (hu : U ⊆ bulk C N)
    (hz : 0 < cut C N) (hp : cut C N < p) (hr : p.Prime)
    (hd : ∀ x ∈ badSet q U, p ∣ x) :
    (badSet q U).card ≤ (primes (N / cut C N)).card := by
  apply card_le_card_of_injOn (fun n => n/p)
  · intro x hx
    have hs := contains h (mem_sdiff.mp (hu (mem_filter.mp hx).1)).1
    have hpr := (Nat.mem_primesLE.mp (divisor hs hr (hd x hx)).2).2
    apply (mem_primes (by positivity)).mpr
    have hw : ((x/p:ℕ):ℝ) * p ≤ N := by
      rw [mul_comm]
      exact_mod_cast (Nat.mul_div_le x p).trans (FanPool.props hs).2.1
    exact ⟨(le_div_iff₀ hz).mpr ((mul_le_mul_of_nonneg_left hp.le
      (Nat.cast_nonneg _)).trans hw),hpr⟩
  intro x hx y hy he
  exact (Nat.div_mul_cancel (hd _ hx)).symm.trans
    ((congrArg (· * p) he).trans (Nat.div_mul_cancel (hd _ hy)))

theorem control (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ U ⊆ bulk C N, bounded C N U → limited C N U := by
  have ha : 0 ≤ a C := by unfold a;positivity
  filter_upwards [threshold hc,FanGlobal.ready (a C),
    FanRange.bounds (C:=a C) ha (by linarith)] with N hz h hr
  intro U hu hb q hq hQ
  have hU : U ⊆ pool (a C) N := hu.trans (sdiff_subset.trans (contains h))
  rcases (badSet q U).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty];exact Nat.zero_le _
  obtain ⟨p,hp,_,hpq,hl⟩ := common hU hx
  have hd (n : ℕ) (hn : n ∈ badSet q U) : p ∣ n := by
    obtain ⟨r,hpr,hn,hrq,hle⟩ := common hU hn
    by_cases he : p = r
    · rwa [he]
    have hv := ((Nat.coprime_primes hp hpr).mpr he).mul_dvd_of_dvd_of_dvd hpq hrq
    have hmul : (p:ℝ)*r ≤ q := by exact_mod_cast Nat.le_of_dvd hq hv
    nlinarith only [hmul,hQ,hr.2.1,mul_lt_mul_of_pos_right hl (hr.1.trans hle),
      mul_lt_mul_of_pos_left hle hr.1]
  rcases le_or_gt (p:ℝ) (cut C N) with hs|hs
  · have hi : badSet q U ⊆ row U p := by
      intro y hy
      have hv := (mem_filter.mp hy).1
      exact mem_filter.mpr ⟨hv,prevents h (hu hv) hp (hd y hy) hs⟩
    exact (card_le_card hi).trans (hb p ((mem_primes (sqrt_nonneg _)).mpr
      ⟨hs.trans hz.2.1,hp⟩))
  exact (far h hu hz.1 hs hp hd).trans hz.2.2.2

theorem principal (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A)
    (ht : limited C N A) : Principal C N D A := by
  intro q hp hq
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (losses_prime hp fun x hx => (hs.1 x hx).1)
  have h₁ := hd.trans (hq.trans (le_mul_of_one_le_right (sqrt_nonneg _)
    (Real.one_le_rpow hl hc)))
  have hy : 0 ≤ tolerance C N := by unfold tolerance;positivity
  have h₂ : ((SignalLift.losses q A).card:ℝ) ≤ tolerance C N :=
    (Nat.cast_le.mpr (ht q hp hq)).trans (Nat.floor_le hy)
  rw [gap_formula q hs.2.2.1,abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr (h₂.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))),
    (sub_le_self _ (Nat.cast_nonneg _)).trans h₁⟩

end
end CensusLimited
