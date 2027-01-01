import GoldbachWaveUnits

/-!
# Separate the intersection from the full bilinear character sum
-/

namespace WaveDiagonal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveUnits WaveComplex OrbitPhase OrbitSieve OrbitOdd ArcFourier MaskCapacity

def charge (C : ℝ) := 36*kappa C+4

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < charge C := by
  have := positive hc
  unfold charge
  positivity

theorem real_value (q : ℕ) [NeZero q] (X Y : Finset ℕ) :
    bilinear q 1 X Y = (lane Y q (fun _ => 1) X : ℂ) := by
  have hr : (bilinear q 1 X Y).re = lane Y q (fun _ => 1) X := by
    simp [bilinear,lane,OrbitPhase.coef,test,Complex.re_sum]
  have hi : (bilinear q 1 X Y).im = 0 := by rw [orthogonal];simp
  exact Complex.ext (by simpa only [Complex.ofReal_re] using hr)
    (by simpa only [Complex.ofReal_im] using hi)

theorem approx {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X Y : Finset ℕ, Side D A X → Side D A Y → ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N →
      ‖bilinear q 1 X Y - (X ∩ Y).card * (q.totient:ℂ)‖ ≤ charge C * N * base N := by
  filter_upwards [OrbitAverage.internal hc,loss hc,ProfileSquares.asymptotics] with N h hu hn
  intro D A hs ht X Y hx hy q hz hq
  have he := (OrbitPhase.approximate Y q (w:=fun _ => 1) (fun _ => norm_one) X).trans
    (h D A hs ht X hx Y hy q (NeZero.pos q))
  have hp := (count X Y q).trans (hu D A hs ht Y hy q hz hq)
  have hg := base_nonneg hn.2.1
  have hh : (q.totient:ℝ) ≤ N := by exact_mod_cast (Nat.totient_le q).trans hq
  have hv : |q.totient*((X ∩ eligible Y q).card:ℝ) - q.totient*((X ∩ Y).card:ℝ)| ≤
      N*(4*base N) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hh hp (abs_nonneg _) (Nat.cast_nonneg _)
  rw [real_value,mul_comm,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans ((add_le_add he hv).trans_eq (by unfold charge; ring))

theorem single (q : ℕ) [NeZero q] (X : Finset ℕ) :
    bilinear q 1 X X = (OrbitSquare.unweighted q ∅ X:ℂ) := by
  have ht (χ : DirichletCharacter ℂ q) : test χ ∅ = 0 := by simp [test]
  simp [bilinear,OrbitSquare.unweighted,ht,Complex.conj_mul']

end
end WaveDiagonal
