import GoldbachArcTriple

/-!
# An inverse linear recovery estimate, uniform down to the logarithmic scale
-/

namespace ArcRecover
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcGram ArcBudget ArcDisk OrbitSquare ProfileDivisors MaskCapacity OrbitSieve

theorem choose {N : ℕ} {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1)
    (hn : 160 ≤ δ * log N) :
    ∃ H : ℕ, 0 < (H:ℝ) ∧ 4 ≤ H*δ ∧ H*δ ≤ 5 ∧
      ∀ j ∈ range (2*H), 2^j ≤ level N ^ 3 := by
  let H := ⌈4/δ⌉₊
  have ha : 4 ≤ (H:ℝ)*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hb : (H:ℝ)*δ ≤ 5 := by
    have hh : (H:ℝ) < 4/δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht := (mul_lt_mul_of_pos_right hh hd)
    rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at ht
    linarith only [ht,hl]
  have hp : 0 < (H:ℝ) := pos_of_mul_pos_left (by linarith only [ha] : (0:ℝ) < H*δ) hd.le
  refine ⟨H,hp,ha,hb,?_⟩
  intro j hj
  have hh := Nat.cast_lt (α:=ℝ) |>.mpr (mem_range.mp hj)
  push_cast at hh
  apply ArcLength.allowed
  apply le_of_mul_le_mul_right _ hd
  linarith only [mul_lt_mul_of_pos_right hh hd,hn,hb]

theorem numeric {H E T V A B δ : ℝ} (hp : 0 < H) (hd : 0 < δ) (hb : H*δ ≤ 5)
    (ha : 0 ≤ A) (hc : 0 ≤ B)
    (h₁ : H^2 * (E-2*H*B) ≤ V) (h₂ : V ≤ 2*H^3*A + H/2*T)
    (h₃ : T-H*E ≤ H^2*B) :
    δ*E ≤ 20*A+25*B := by
  have he : E ≤ H*(4*A+5*B) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hp.le]
  linarith only [mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ 4*A+5*B by positivity)]

theorem main {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 160 ≤ δ*log N →
      δ*unweighted q D A ≤ 20*localEnergy q D A z δ + 25*factor C*N*base N := by
  filter_upwards [ArcBudget.uniform hc,ArcMatrix.estimate hc,ProfileSquares.asymptotics]
    with N h he hn
  intro D A hs ht q hz hq ho z hZ δ hd hl hv
  obtain ⟨H,hp,h₁,h₂,hw⟩ := choose hd hl hv
  have h₃ := h D A hs ht q hz hq ho
  have h₄ := ArcTriple.lower ho D A hZ
    (mul_nonneg (mul_nonneg (ArcBudget.pos hc).le (Nat.cast_nonneg (α:=ℝ) N))
      (base_nonneg hn.2.1)) (H:=H) (fun j hj hp => h₃ j hp (hw j hj))
  have h₅ := ArcTriple.upper ho D A hZ hd h₁
  have h₆ := (abs_le.mp (he D A hs ht q hz hq ho H
    (fun j hj => hw j (mem_range.mpr (by have := mem_range.mp hj;omega))) z hZ)).2
  have ha : 0 ≤ localEnergy q D A z δ := sum_nonneg (fun _ _ => nonneg D A _)
  have hb := mul_nonneg (mul_nonneg (ArcBudget.pos hc).le (Nat.cast_nonneg (α:=ℝ) N))
      (base_nonneg hn.2.1)
  exact (numeric hp hd h₂ ha hb h₄ h₅ h₆).trans_eq (by ring)

end
end ArcRecover
