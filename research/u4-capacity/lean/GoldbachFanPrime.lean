import GoldbachTileDensity

/-!
# Two-sided prime number estimates with an arbitrarily small multiplicative slack
-/

namespace FanPrime
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open PrimeWindow

def slack (b : ℝ) := 1 < b ∧ b ≤ 2

theorem narrow {b : ℝ} {f : ℝ → ℝ} (h : ContinuousAt f 1)
    (hf : f 1 < b) : ∃ u : ℝ, slack u ∧ f u < b := by
  have ha : ∀ᶠ u : ℝ in 𝓝[>] (1:ℝ), f u < b :=
    (h.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hf)
  have hc : ∀ᶠ u : ℝ in 𝓝[>] (1:ℝ), 1 < u := self_mem_nhdsWithin
  have hd : ∀ᶠ u : ℝ in 𝓝[>] (1:ℝ), u < 2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  obtain ⟨u,hu,he,ht⟩ := (ha.and (hc.and hd)).exists
  exact ⟨u,⟨he,ht.le⟩,hu⟩

theorem theta_pnt {b : ℝ} (hb : slack b) :
    ∀ᶠ n : ℕ in atTop, 1/b ≤ theta n / n ∧ theta n / n ≤ b := by
  have hp := zero_lt_one.trans hb.1
  have h := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (Ioo_mem_nhds ((div_lt_one hp).mpr hb.1) hb.1)] with n hn
  change Chebyshev.theta (n:ℝ) / n ∈ Set.Ioo (1/b) b at hn
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hn
  exact ⟨hn.1.le,hn.2.le⟩

theorem pi_pnt {b : ℝ} (hb : slack b) :
    ∀ᶠ x : ℝ in atTop, 1/b*(x/log x) ≤ (primes x).card ∧
      ((primes x).card:ℝ) ≤ b*(x/log x) := by
  have hne : ∀ᶠ t : ℝ in atTop, t / log t ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  have hp := zero_lt_one.trans hb.1
  filter_upwards [eventually_gt_atTop 1,
    h.eventually (Ioo_mem_nhds ((div_lt_one hp).mpr hb.1) hb.1)] with x hx hu
  change ((⌊x⌋₊.primeCounting:ℝ) / (x / log x)) ∈ Set.Ioo (1/b) b at hu
  have ht := div_pos (by linarith : 0 < x) (Real.log_pos hx)
  rw [primes,Nat.primesLE_card_eq_primeCounting]
  exact ⟨((lt_div_iff₀ ht).mp hu.1).le,((div_lt_iff₀ ht).mp hu.2).le⟩

theorem step (n : ℕ) (hn : 0 < n) :
    aux (n+1) - aux n = (theta n / n) * (1 / ((n:ℝ)+1)) := by
  have h : logSum (n+1) - logSum n = (theta (n+1) - theta n) / ((n:ℝ)+1) := by
    have sub := nested (Nat.le_succ n)
    unfold logSum theta
    rw [← eq_sub_iff_add_eq.mpr (sum_sdiff sub),← eq_sub_iff_add_eq.mpr (sum_sdiff sub),
      Finset.sum_div]
    apply sum_congr rfl
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
    have hnot : ¬ p ≤ n := fun e => h₂ (Nat.mem_primesLE.mpr ⟨e,h₄⟩)
    simp [show p = n+1 by omega]
  unfold aux
  push_cast
  rw [sub_div] at h
  have he : theta n / n - theta n / ((n:ℝ)+1) = theta n / n * (1/((n:ℝ)+1)) := by
    field_simp
    ring
  linarith only [he,h]

end
end FanPrime
