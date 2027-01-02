import GoldbachCensusBulk

/-!
# The row budget has a sharp leading term for all sufficiently large N
-/

namespace CensusAsymptotic
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusSelect CensusScale FanScale FanPrime FanPool

variable {C H : ℝ} {N : ℕ}

theorem trim {a : ℝ} (h : FanGlobal.Ready a N) :
    (columns N).filter (fun x => x.minFac ∉ primes (low a N)) ⊆ pool a N := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hm,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hm
  have hh : low a N < x.minFac := lt_of_not_ge fun hw =>
    he ((mem_primes h.1).mpr ⟨hw,Nat.minFac_prime hl.ne'⟩)
  exact mem_core.mpr ⟨mem_Icc.mpr ⟨hl,hu.le⟩,central_of_large_minFac hl hu hp h.2.1 hh⟩

theorem upper (hc : 0 ≤ C) (hh : 4*(C+1) < H) :
    ∀ᶠ N : ℕ in atTop, (budget C N:ℝ) ≤ H*V N := by
  obtain ⟨b,hb,hb'⟩ := narrow (b:=H) (f:=fun x => 4*x^3*(C+1))
    (by fun_prop) (by simpa using hh)
  filter_upwards [FanGlobal.ready (C+1),FanRows.total (by positivity : 0 ≤ C+1) hb,
    FanTail.budget hc 0,absorb hb' 76,ProfileSquares.asymptotics] with N h hr ht ha hn
  rw [Nat.cast_zero,add_zero,pow_zero,mul_one] at ht
  let U := (columns N).filter fun x => x.minFac ∉ primes (low (C+1) N)
  have hs : U ⊆ columns N := filter_subset _ _
  have hu : roomIn C N U ≤ (pool (C+1) N).card := by
    refine le_trans ?_ (card_le_card (show U ⊆ pool (C+1) N from trim h))
    conv_rhs => rw [← maps hs]
    exact sum_le_sum fun _ _ => min_le_right _ _
  have hv := (Nat.cast_le (α:=ℝ) |>.mpr hu).trans ((FanPool.size h.1).trans hr.2)
  have hL := hn.2.1
  have hT : 0 ≤ tolerance C N := by unfold tolerance;positivity
  have hm : (cap C N:ℝ) ≤ tolerance C N + 1 := (Nat.floor_le hT).trans
    (le_add_of_nonneg_right zero_le_one)
  have hp := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ)
    (primes (low (C+1) N)).card)).trans ht
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (discard C N (columns N) (primes (low (C+1) N)))
  rw [Nat.cast_add,Nat.cast_mul] at hd
  change (budget C N:ℝ) ≤ (roomIn C N U:ℝ) + _ at hd
  linarith only [hd,hp,hv,ha]

theorem pool_lower {b : ℝ} (ha : 0 ≤ b) (hb : b < C+1) :
    ∀ᶠ N : ℕ in atTop, (pool b N).card ≤ budget C N + 1 := by
  filter_upwards [FanRange.bounds ha hb] with N h
  let U := (pool b N).erase N
  have hs : U ⊆ columns N := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨hl,hu,hp,_⟩ := props hx
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,lt_of_le_of_ne hu hne⟩,hp⟩
  have hv : bounded C N U := by
    intro p hp
    obtain ⟨hle,hpr⟩ := (mem_primes (sqrt_nonneg _)).mp hp
    have hsub : row U p ⊆ SignalLift.losses p U := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,fun hc => hpr.coprime_iff_not_dvd.mp hc.symm
        (he ▸ Nat.minFac_dvd x)⟩
    have hw : (primes (high b N)).card ≤ cap C N := Nat.le_floor h.2.2
    exact (card_le_card hsub).trans ((FanFactor.count (show U ⊆ pool b N from erase_subset _ _)
      h.1 hpr.pos (hle.trans h.2.1)).trans hw)
  have hu : U.card ≤ budget C N :=
    (CensusSelect.size hs hv).trans_le (monotone C N hs)
  have ht : (pool b N).card ≤ U.card + 1 := by
    by_cases hm : N ∈ pool b N
    · exact (card_erase_add_one hm).ge
    simp [U,hm]
  exact ht.trans (Nat.add_le_add_right hu _)

theorem lower (hc : 0 ≤ C) (hh : H < 4*(C+1)) :
    ∀ᶠ N : ℕ in atTop, H*V N ≤ (budget C N:ℝ) := by
  obtain ⟨b,hb,hb'⟩ := narrow (b:=4*(C+1)) (f:=fun x => H*x^3)
    (by fun_prop) (by simpa using hh)
  have hp := zero_lt_one.trans hb.1
  have hv : 0 < C+1 := by positivity
  have ha : 0 ≤ (C+1)/b := by positivity
  have hl : (C+1)/b < C+1 := div_lt_self hv hb.1
  have hs : H < 4*((C+1)/b)/b^2 := by field_simp;linarith only [hb']
  filter_upwards [FanStock.lower ha hb,pool_lower ha hl,absorb hs 33,FanSupply.errors]
    with N ht hu he hn
  have hm := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_add,Nat.cast_one] at hm
  linarith only [he,hm,ht,hn.1]

end
end CensusAsymptotic
