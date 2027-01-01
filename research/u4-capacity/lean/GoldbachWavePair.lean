import GoldbachWaveLocal

/-!
# A sharp-cutoff mean square for all complex pairings of two columns
-/

namespace WavePair
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveUnits WaveComplex WaveBudget WaveLocal MaskCapacity ArcDisk ZMod

def error (C : ℝ) := 2*(price C ^ 2+(2*cost C)^2)

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < error C := by
  have := WaveBudget.positive hc
  unfold error
  positivity

variable {q : ℕ} [NeZero q]

def excess (q : ℕ) [NeZero q] (X Y : Finset ℕ) (p : ℂ) (δ : ℝ) :=
  part q (residual X Y) p δ

theorem formula (X Y : Finset ℕ) (p : ℂ) (δ : ℝ) :
    excess q X Y p δ =
      2*(∑ χ ∈ disk q p δ, conj (test χ Y)*test χ X) -
        2*((disk q p δ).card:ℂ)*(X ∩ Y).card := by
  simp only [excess,part,WaveBudget.residual,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem mixed (X Y : Finset ℕ) (hd : Disjoint X Y) (p : ℂ) (δ : ℝ) :
    excess q X Y p δ = 2*(∑ χ ∈ disk q p δ, conj (test χ Y)*test χ X) := by
  rw [formula,disjoint_iff_inter_eq_empty.mp hd,card_empty,Nat.cast_zero,mul_zero,sub_zero]

theorem square (X : Finset ℕ) (p : ℂ) (δ : ℝ) :
    excess q X X p δ =
      ((localEnergy q ∅ X p δ - 2*((disk q p δ).card:ℝ)*X.card : ℝ) : ℂ) := by
  have ht (χ : DirichletCharacter ℂ q) : test χ ∅ = 0 := by simp [test]
  rw [formula,inter_self,localEnergy]
  simp only [mass,ht,sub_zero,Complex.conj_mul',← mul_sum]
  push_cast
  rfl

theorem main {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X Y : Finset ℕ, Side D A X → Side D A Y → ∀ q : ℕ, ∀ (_ : NeZero q),
      sqrt N < q → q ≤ N → Odd q → ∀ z : ℂ, ‖z‖ = 1 → ∀ δ : ℝ,
      ∑ t : ZMod q.totient, ‖excess q X Y (z*stdAddChar t) δ‖^2 ≤
        q.totient * error C * (N * base N)^2 := by
  filter_upwards [moments hc,variation hc,ProfileSquares.asymptotics] with N h hv hn
  intro D A hs ht X Y hx hy q hz hl hq ho z hZ δ
  have hm (j : ℕ) (hj : (j:ℝ) ≤ log N/16) :=
    And.intro (h D A hs ht X Y hx hy q hz hl hq ho j hj)
      (h D A hs ht Y X hy hx q hz hl hq ho j hj)
  have he := WaveComplex.rms (w:=residual X Y) ho (zero_lt_one.trans_le hn.2.1)
    (fun j hj => by rw [WaveBudget.swap];exact hm j hj)
    (hv D A hs ht X Y hx hy q hz hl hq ho) hZ δ
  exact he.trans_eq (by unfold error;ring)

end
end WavePair
