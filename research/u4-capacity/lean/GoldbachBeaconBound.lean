import GoldbachBeaconBand
import GoldbachBeaconTail

/-!
# A transfer inequality uniform in the small sieve level
-/

namespace BeaconBound
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanFactor BeaconCells SieveDiagonal EulerBounds ExplicitCertificates FanScale

def cost (C : ℝ) := 6*2097152*(2*(C+260)+12)
def err (N : ℕ) := (N:ℝ)/(log N)^4
def ratio (N : ℕ) := E N.primeFactors

theorem basic {C : ℝ} (hc : 0 ≤ C) : 0 < cost C := by unfold cost; positivity

theorem charge {C : ℝ} {N Q R : ℕ} (hc : 0 ≤ C) (hn : 1 ≤ (N:ℝ)) (hl : 1 ≤ log N)
    (hr : 1 ≤ R) (hq : Q ≤ R) (hu : (R:ℝ)^4 ≤ lower (C+260) N) :
    2*(Q:ℝ) + sqrt N*(R:ℝ)^4 + Q * (tolerance C N + Q) ≤ 8*err N := by
  have hv : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hx : (Q:ℝ) ≤ R := by exact_mod_cast hq
  have h₁ := hx.trans (le_self_pow₀ hv (by decide : (4:ℕ) ≠ 0))
  have h₂ := (pow_le_pow_left₀ (Nat.cast_nonneg _) hx 2).trans
    (pow_le_pow_right₀ hv (by decide : (2:ℕ) ≤ 4))
  have hh := overhead hc (show C ≤ C+260 by linarith) hl hn hu
  have ht : 0 ≤ tolerance C N := by
    have := zero_lt_one.trans_le hl
    unfold tolerance
    positivity
  rw [err,← mul_div_assoc]
  linarith only [hh,hx,h₂,mul_le_mul_of_nonneg_right h₁ ht]

theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ x : ℕ, BeaconMass.ready x → x ≤ cutoff N →
      ∀ D A : Finset ℕ, Shape N D A → Principal C N D A →
      ∀ H : ℝ, 0 ≤ H → quiet N (x^32) D A H →
      ((representations N).card:ℝ) ≤
        2*((x:ℝ)^32*H + cost C * ratio N * J N * log (log N) / log x + 10 * err N) := by
  let U := C + 260
  have hU : 0 ≤ U := by unfold U;linarith
  obtain ⟨K,hK,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [scale_bound U,CapacityUpper.lower_wide U,
    (CapacityUpper.lower_grows U).eventually (eventually_ge_atTop K),
    ProfileSquares.asymptotics,BeaconMass.large,eventually_gt_atTop 1,
    TwistLevels.grow.eventually (eventually_ge_atTop ((2:ℝ)^256))]
    with N hb hwide hy hn hm hv hL
  intro he x hx hz D A hs hp H hH hh
  let z := x^16
  let Z := (cutoff N)^16
  let Q := z^2
  let R := Z^2
  have hz₁ : 1 ≤ z := one_le_pow₀ hx.1.le
  have hz₂ : z ≤ Z := Nat.pow_le_pow_left hz 16
  have hZ := hz₁.trans hz₂
  have hR : 1 ≤ R := one_le_pow₀ hZ
  have hq : Q ≤ R := Nat.pow_le_pow_left hz₂ 2
  have hN : (1:ℝ) < N := by exact_mod_cast hv
  have hl := hn.2.1
  have hℓ := zero_lt_one.trans_le hl
  have hhi := (price hU hl hN.le).1
  have hcut : (R:ℝ)^4 ≤ lower U N := wide_cut hU hl (ExplicitCertificates.level hn.1) hb
  have hv₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hy₁ : (R:ℝ)^2 ≤ lower U N :=
    (pow_le_pow_right₀ hv₁ (by decide : (2:ℕ) ≤ 4)).trans hcut
  have hq' : (Q:ℝ) ≤ sqrt N := (Nat.cast_le.mpr hq).trans
    ((le_self_pow₀ hv₁ (by decide : (4:ℕ) ≠ 0)).trans (hcut.trans hhi))
  change (2:ℝ)^256 ≤ log N at hL
  have hw := (hband _ hy _ hhi).2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower U N) (sqrt N) ≤
      (2*U+12) * log (log N) := by linarith
  have hpos : 0 < lower U N := by linarith only [hK,hy]
  let w := coeffs he hz₁
  let k := w.kernel N
  have hcore := BeaconBand.main he hx hZ hz₂ hm.2 hN hy₁ hpos hwide hs.2.1
  have hE := zero_le_one.trans (UniformPairs.factor_one N)
  have ht := zero_lt_one.trans_le hx.2.1
  have hmain : (∑ a ∈ core U N A, k.weight a) ≤
      cost C * ratio N * J N * log (log N) / log x + sqrt N*(R:ℝ)^4 := by
    refine hcore.trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_left hweight (by positivity :
      0 ≤ (6*(N:ℝ)/log N)*(2097152 * E N.primeFactors / (log N * log x)))).trans_eq ?_
    unfold U cost ratio J
    ring
  have hsmall : (Q:ℝ)^8 ≤ sqrt N := (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hq) 8).trans (ExplicitCertificates.level hn.1)
  have ho : (∑ a ∈ A \ core U N A, k.weight a) ≤ 2*err N := by
    refine (BeaconTail.outside_weight k hs hp.pass hhi hl hb).trans ?_
    exact (tail_cost hc hl hN.le (w.moment hn.1 hsmall hL)).trans_eq (by unfold err;ring)
  have eq : Q = x^32 := by unfold Q z;rw [← pow_mul]
  rw [← eq] at hh
  have hc' := BeaconTransfer.transfer hs hp he hz₁ hq' hH hh
  have hi : core U N A ⊆ A := fun _ ha => (mem_core.mp ha).1
  have hj := sum_sdiff hi (f:=k.weight)
  have hg := charge hc hN.le hl hR hq hcut
  have hf := PairedBound.paired_le hs (w.majorizes N)
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (pair_cover hs)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hd
  rw [← Nat.cast_pow,← eq]
  change (∑ d ∈ D, k.weight d) ≤ (∑ n ∈ A, k.weight n) +
    (Q:ℝ)*(H + tolerance C N + Q) at hc'
  change ((paired N D).card:ℝ) ≤ 2*(Q:ℝ) + ∑ d ∈ D, k.weight d at hf
  linarith only [hd,hf,hc',hj,ho,hg,hmain]

end
end BeaconBound
