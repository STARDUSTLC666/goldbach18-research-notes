import GoldbachWaveBudget

/-!
# A short arc bound for each arbitrary subset of either side
-/

namespace WaveMass
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSquare ArcGram ArcDisk ArcLength WaveUnits WaveDiagonal MaskCapacity OrbitSieve ProfileDivisors

def totalPrice (C : ℝ) := kappa C + charge C
def localPrice (C : ℝ) := 4*(2*ArcCount.constant C + 272*totalPrice C)

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < totalPrice C ∧ 0 < localPrice C := by
  have := OrbitSieve.positive hc
  have := WaveDiagonal.pos hc
  unfold localPrice totalPrice ArcCount.constant
  constructor <;> positivity

theorem single_upper {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X : Finset ℕ, Side D A X → ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N →
      unweighted q ∅ X ≤ totalPrice C * N * base N * log N := by
  filter_upwards [WaveDiagonal.approx hc,cardinal hc,ProfileSquares.asymptotics] with N h hk hn
  intro D A hs ht X hx q hz hq
  have he := h D A hs ht X X hx hx q hz hq
  rw [WaveDiagonal.single,inter_self,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  have hi := mul_le_mul ((size hs hx).trans (hk D A hs ht))
    (show (q.totient:ℝ) ≤ N by exact_mod_cast (Nat.totient_le q).trans hq)
    (Nat.cast_nonneg _) (by have := positive hc;have := base_nonneg hn.2.1;positivity)
  have hv : 0 ≤ charge C*N*base N := by
    have := WaveDiagonal.pos hc
    have := base_nonneg hn.2.1
    positivity
  unfold totalPrice
  linarith only [hi,(abs_le.mp he).2,le_mul_of_one_le_right hv hn.2.1]

theorem kernel_upper {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X : Finset ℕ, Side D A X → ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q →
      ∀ H : ℕ, (∀ j ∈ range H, 2^j ≤ level N ^ 3) → ∀ p : ℂ, ‖p‖ = 1 →
      total q ∅ X p H - H * unweighted q ∅ X ≤
        (H:ℝ)^2*(2*ArcCount.constant C*N*base N) := by
  filter_upwards [WaveBudget.high hc,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht X hx q hz hq ho H hh p hp
  have ha (i j : ℕ) (hj : j ∈ range H) (hl : i < j) :
      |cell q ∅ X p i j| ≤ 2*ArcCount.constant C*N*base N := by
    have hj' : j-i ∈ range H := mem_range.mpr ((Nat.sub_le j i).trans_lt (mem_range.mp hj))
    have he := h D A hs ht X X hx hx q hz hq ho _ (Nat.sub_pos_of_lt hl) (hh _ hj')
    have heq (m : ℕ) : ArcBudget.corr q m ∅ X = ArcFourier.bilinear q m X X := by
      have ht' (χ : DirichletCharacter ℂ q) : test χ ∅ = 0 := by simp [test]
      simp [ArcBudget.corr,ArcFourier.bilinear,ht',Complex.conj_mul']
    rw [← heq] at he
    exact (ArcGram.upper ho ∅ X hp hl.le).trans he
  rw [ArcGram.expand]
  have hb : 0 ≤ 2*ArcCount.constant C*N*base N := by
    have := positive hc
    have := base_nonneg hn.2.1
    unfold ArcCount.constant
    positivity
  refine (le_abs_self _).trans (ArcMatrix.error_bound hb (diagonal ho ∅ X hp) ?_)
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact ha i j hj hl
  rw [symmetric q ∅ X p i j]
  exact ha j i hi hl

theorem short {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X : Finset ℕ, Side D A X → ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q →
      ∀ p : ℂ, ‖p‖ = 1 → localEnergy q ∅ X p (128/log N) ≤ localPrice C*N*base N := by
  filter_upwards [kernel_upper hc,single_upper hc,ProfileSquares.asymptotics] with N h hu hn
  intro D A hs ht X hx q hz hq ho p hp
  have hl := zero_lt_one.trans_le hn.2.1
  let H := depth N (128/log N)
  obtain ⟨ha,hb,hp',hw⟩ := scale_choice (N:=N) (by positivity : 0 ≤ 128/log N)
  have hd : (0:ℝ) < H := Nat.cast_pos.mpr ha
  have te : log N ≤ (H:ℝ)*272 := by
    rw [mul_assoc,div_mul_cancel₀ _ hl.ne'] at hb
    exact hb.trans_eq (by norm_num [H])
  have hv := hu D A hs ht X hx q hz hq
  have hp₁ := h D A hs ht X hx q hz hq ho H hp' p hp
  have hp₂ := capture ho ∅ X hp hw
  have he := hv.trans (mul_le_mul_of_nonneg_left te
    (by have := (pos hc).1;have := base_nonneg hn.2.1;positivity))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  unfold localPrice
  linarith only [hp₁,hp₂,mul_le_mul_of_nonneg_left he hd.le]

end
end WaveMass
