import GoldbachCensusCost

/-!
# Exact extremality from integer powers at a general, possibly nonsquare target
-/

namespace CensusMaximum
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScreen CensusReserve EchoMaximum RelayPower FanFactor

def checks (N : ℕ) (D A : Finset ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q], q*q ≤ N → ∃ j : ℕ, j ≤ 5 ∧
    mass (iterate (bias (q:=q) D A) j)^2 ≤ (N:ℝ)^(2^j : ℕ)

variable {N : ℕ} {C : ℝ} {Q D A : Finset ℕ}

theorem implies (ht : Tests C N D A) : Principal C N D A := by
  intro q hp hr
  have : NeZero q := ⟨hp.ne'⟩
  exact ht q 1 hr

theorem test (h : checks N D A) : Tests 0 N D A := by
  intro q inst χ hq
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) hq 2
  rw [sq_sqrt (Nat.cast_nonneg _),sq] at hh
  obtain ⟨j,_,hv⟩ := h q (by exact_mod_cast hh)
  have hu : mass (iterate (bias (q:=q) D A) j) ≤ sqrt N ^ (2^j:ℕ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul,mul_comm (2^j:ℕ),pow_mul,sq_sqrt (Nat.cast_nonneg _)]
    exact hv
  have he := certify (sqrt_nonneg _) hu χ
  rw [read_bias,norm_sub_rev] at he
  rwa [tolerance,Real.rpow_zero,mul_one]

theorem principal_upper (hs : Shape N D A) (ht : Principal C N D A) (hq : allowed N Q) :
    D.card ≤ price C N Q := by
  have hb (q : ℕ) (h : q ∈ Q) : (WholeEnergy.badSet q A).card ≤
      q.primeFactors.card + cap C N := by
    obtain ⟨hp,hr⟩ := hq q h
    have ht' := ht q hp hr
    rw [gap_formula q hs.2.2.1,abs_le] at ht'
    have hu : SignalLift.losses q D ⊆ q.primeFactors := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have hv := (hs.1 _ hx).1
      exact Nat.mem_primeFactors.mpr ⟨hv,of_not_not (mt hv.coprime_iff_not_dvd.mpr he),hp.ne'⟩
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hu)
    have hf : tolerance C N < (cap C N:ℝ)+1 := Nat.lt_floor_add_one _
    change (SignalLift.losses q A).card ≤ _
    apply Nat.lt_succ_iff.mp
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [hh,hf,ht'.1]
  rw [hs.2.2.1]
  exact (EchoCap.slot_bound hs Q).trans (Nat.add_le_add le_rfl (sum_le_sum hb))

theorem exact_maximum (hq : allowed N Q) (hs : Shape N D A)
    (hk : D.card = price 0 N Q) (hc : checks N D A) :
    IsGreatest (attainable N 0) D.card ∧ IsGreatest {k | possible 0 N k} D.card := by
  have ht := test hc
  constructor
  · refine ⟨⟨D,A,hs,ht,rfl⟩,?_⟩
    rintro k ⟨U,V,hU,hV,rfl⟩
    exact (certificate hU hV hq).trans_eq hk.symm
  refine ⟨⟨D,A,hs,implies ht,rfl⟩,?_⟩
  rintro k ⟨U,V,hU,hV,rfl⟩
  exact (principal_upper hU hV hq).trans_eq hk.symm

end
end CensusMaximum
