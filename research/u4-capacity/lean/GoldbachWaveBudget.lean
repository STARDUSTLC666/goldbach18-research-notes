import GoldbachWaveDiagonal

/-!
# Moments of a pair of columns after subtracting the common diagonal
-/

namespace WaveBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveUnits WaveComplex WaveDiagonal OrbitSieve OrbitOdd ArcFourier MaskCapacity ProfileDivisors

variable {q : ℕ} [NeZero q]

def residual (X Y : Finset ℕ) (χ : DirichletCharacter ℂ q) :=
  2 * (conj (test χ Y) * test χ X - ((X ∩ Y).card:ℂ))

def price (C : ℝ) := charge C + 2*ArcCount.constant C

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < price C := by
  have := WaveDiagonal.pos hc
  have := OrbitSieve.positive hc
  unfold price ArcCount.constant
  positivity

omit [NeZero q] in
theorem swap (X Y : Finset ℕ) :
    (fun χ : DirichletCharacter ℂ q => conj (residual X Y χ)) = residual Y X := by
  funext χ
  simp [residual,inter_comm X Y,mul_comm]
  exact Or.inl (map_ofNat _ 2)

theorem identity (X Y : Finset ℕ) (j : ℕ) :
    coef q (residual X Y) j = bilinear q (2^j) X Y -
      (X ∩ Y).card * ArcBudget.corr q (2^j) ∅ {1} := by
  rw [WaveComplex.coef,bilinear,ArcFlat.kernel_eq,OrbitOdd.kernel,mul_sum,mul_sum,mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun χ _ => ?_
  rw [residual,Nat.cast_pow,Nat.cast_ofNat,map_pow,Nat.cast_one,ZMod.inv_one,map_one]
  ring

theorem flat (hq : 2 < q) : ArcBudget.corr q 1 ∅ {1} = q.totient := by
  have he : ¬ q ∣ 1+1 := Nat.not_dvd_of_pos_of_lt (by decide) hq
  rw [ArcFlat.kernel_eq,OrbitOdd.formula (Nat.coprime_one_left _),ite_eq_left
    (Nat.ModEq.refl _),ite_eq_right he,sub_zero]

theorem high {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X Y : Finset ℕ, Side D A X → Side D A Y → ∀ q : ℕ, ∀ (_ : NeZero q),
      q ≤ N → Odd q → ∀ j : ℕ, 1 ≤ j → 2^j ≤ level N ^ 3 →
      ‖bilinear q (2^j) X Y‖ ≤ 2*ArcCount.constant C*N*base N := by
  filter_upwards [ArcCount.full hc] with N h
  intro D A hs ht X Y hx hy q hz hq ho j hj hm
  have he := h D A hs ht X hx Y hy q (NeZero.pos q) hq ho j hj hm
  exact (ArcFourier.bound q _ _ _).trans ((add_le_add (he false) (he true)).trans_eq (by ring))

theorem moments {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X Y : Finset ℕ, Side D A X → Side D A Y → ∀ q : ℕ, ∀ (_ : NeZero q),
      sqrt N < q → q ≤ N → Odd q → ∀ j : ℕ, (j:ℝ) ≤ log N/16 →
      ‖coef q (residual X Y) j‖ ≤ price C*N*base N := by
  filter_upwards [high hc,WaveDiagonal.approx hc,ProfileSquares.asymptotics,
    eventually_ge_atTop 4] with N h hw hn hN
  intro D A hs ht X Y hx hy q hz hl hq ho j hj
  rw [identity]
  have hh := OrbitSieve.positive hc
  have hg := base_nonneg hn.2.1
  have hp : 0 ≤ ArcCount.constant C := by unfold ArcCount.constant;positivity
  have hu := WaveDiagonal.pos hc
  unfold price
  by_cases he : j = 0
  · have ht' : (2:ℝ) ≤ sqrt N :=
      (le_sqrt (by norm_num) (Nat.cast_nonneg N)).mpr (by norm_num;exact_mod_cast hN)
    rw [he,pow_zero,flat (by exact_mod_cast ht'.trans_lt hl : 2 < q)]
    exact (hw D A hs ht X Y hx hy q hz hq).trans (by gcongr;linarith)
  have hi := ArcLength.allowed hj
  have hf := norm_le_zero_iff.mp (ArcFlat.powers hn.1 hl j hi (Nat.pos_of_ne_zero he))
  rw [hf,mul_zero,sub_zero]
  exact (h D A hs ht X Y hx hy q hz hq ho j (Nat.pos_of_ne_zero he) hi).trans
    (by gcongr;linarith)

end
end WaveBudget
