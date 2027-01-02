import GoldbachEchoCost
import GoldbachEchoUniform

/-!
# A single predictable modulus for every admissible replacement
-/

namespace EchoModel
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoPairs EchoSelect EchoShape

def small (N : ℕ) := ⌊sqrt N⌋₊

def fits (N : ℕ) (J : Finset ℕ) : Prop :=
  J ⊆ Icc 1 (small N) ∧ (J.card:ℝ) ≤ 16 * log N^6 / log (log N)^2 ∧
  ∀ X ⊆ range N, scale N ≤ X.card → ∀ t : ℕ, 0 < t → (t:ℝ) ≤ sqrt N → ∀ a : ℕ,
    |scaled X (original N) t a - scaled X (original N) (t.gcd (modulus J)) a| ≤
      (X.card:ℝ)*volume N/log N

theorem preselect : ∀ᶠ N : ℕ in atTop, ∃ J, fits N J := by
  filter_upwards [EchoShape.plentiful,ProfileSquares.asymptotics] with N hp h
  have hn := h.1
  have hl := zero_lt_one.trans_le h.2.1
  have hu := zero_lt_one.trans_le h.2.2.1
  have hh : 0 < volume N := lt_of_lt_of_le (by positivity) hp
  have hf : 0 < scale N := by unfold scale;positivity
  have hq : 1 ≤ small N := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  obtain ⟨J,hJ,hw,hX⟩ := EchoUniform.universal (before N) hn hq hf
    (by positivity : 0 < 1/log N) hh
  have hs : (small N:ℝ)^2 ≤ N :=
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (sqrt_nonneg N)) 2).trans_eq
      (sq_sqrt (Nat.cast_nonneg _))
  have hW := hw.trans (pow_le_pow_left₀ (by positivity)
    (show (N:ℝ)+(small N:ℝ)^2 ≤ 2*N by linarith only [hs]) 2)
  refine ⟨J,hJ,EchoCost.length hn h.2.1 h.2.2.1 hp hW,?_⟩
  intro X hx hk t ht hr a
  exact (hX X hx hk t (mem_Icc.mpr ⟨ht,Nat.le_floor hr⟩) a).trans_eq (by unfold volume;ring)

theorem all_swaps {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ J, fits N J → ∀ D A,
      Shape N D A → Tests C N D A → scale N ≤ D.card →
      ∀ t : ℕ, 0 < t → (t:ℝ) ≤ sqrt N → ∀ a : ℕ,
      |scaled A (after N D A) t a - scaled D (original N) (t.gcd (modulus J)) a| ≤
        2*((D.card:ℝ)*volume N/log N) := by
  filter_upwards [EchoCost.pay hc,ProfileSquares.asymptotics] with N hp h
  intro J hj D A hs ht hk t hq hr a
  have hB := EchoTransfer.both hc h.1 h.2.1 hs ht hq hr a
  have hu : 0 ≤ volume N := Nat.cast_nonneg _
  have hv := hp.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hu)
    (zero_le_one.trans h.2.1))
  refine (abs_sub_le _ (scaled D (original N) t a) _).trans ?_
  rw [two_mul]
  exact add_le_add (hB.trans hv) (hj.2.2 D ((deletion hs).trans (before N)) hk t hq hr a)

theorem coprime {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∃ J, fits N J ∧ ∀ D A,
      Shape N D A → Tests C N D A → scale N ≤ D.card →
      ∀ t : ℕ, 0 < t → (t:ℝ) ≤ sqrt N → t.Coprime (modulus J) → ∀ a : ℕ,
      |scaled A (after N D A) t a - (D.card:ℝ)*volume N| ≤
        2*((D.card:ℝ)*volume N/log N) := by
  filter_upwards [preselect,all_swaps hc] with N hj h
  obtain ⟨J,hj⟩ := hj
  refine ⟨J,hj,?_⟩
  intro D A hs ht hk t hq hr hcp a
  have hh := h J hj D A hs ht hk t hq hr a
  rw [hcp.gcd_eq_one,base] at hh
  exact hh

end
end EchoModel
