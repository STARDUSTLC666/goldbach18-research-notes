import GoldbachEchoPairs

/-!
# One set of denominators for every dense first summand
-/

namespace EchoUniform
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoPairs EchoSelect PrismRows

variable {N Q t : ℕ} {X Y : Finset ℕ}

theorem nn (U : Finset ℕ) (m t : ℕ) : 0 ≤ mass U m t :=
  sum_nonneg fun _ _ => PrismRows.nonneg _ _

theorem cap (hx : X ⊆ range N) (hn : 1 ≤ N) (ht : t ∈ Icc 1 Q) (m : ℕ) :
    mass X m t ≤ ((N:ℝ)+(Q:ℝ)^2)*X.card := by
  have hq := (mem_Icc.mp ht).1.trans (mem_Icc.mp ht).2
  refine le_trans ?_ (PrismRows.large hx hn hq)
  exact sum_le_sum_of_subset_of_nonneg (EchoSelect.subset ht)
    (fun _ _ _ => PrismRows.nonneg _ _)

theorem selected (hy : Y ⊆ range N) (hn : 1 ≤ N) (hq : 1 ≤ Q)
    {e : ℝ} (he : 0 < e) :
    ∃ J ⊆ Icc 1 Q, (J.card:ℝ)*e ≤ ((N:ℝ)+(Q:ℝ)^2)*Y.card ∧
      ∀ X ⊆ range N, ∀ t ∈ Icc 1 Q, ∀ a : ℕ,
        (scaled X Y t a - scaled X Y (t.gcd (modulus J)) a)^2 ≤
          ((N:ℝ)+(Q:ℝ)^2)*X.card*e := by
  obtain ⟨J,hJ,hw,hv⟩ := EchoSelect.choose Q (energy Y) (nonneg Y) he
  refine ⟨J,hJ,hw.trans (PrismRows.large hy hn hq),?_⟩
  intro X hx t ht a
  exact (EchoPairs.bound X Y (mem_Icc.mp ht).1 (modulus J) a).trans
    (mul_le_mul (cap hx hn ht _) (hv _ ht).le (nn _ _ _) (by positivity))

theorem universal (hy : Y ⊆ range N) (hn : 1 ≤ N) (hq : 1 ≤ Q)
    {F δ : ℝ} (hf : 0 < F) (hd : 0 < δ) (hh : 0 < (Y.card:ℝ)) :
    ∃ J ⊆ Icc 1 Q,
      (J.card:ℝ) * δ^2 * F * Y.card ≤ ((N:ℝ)+(Q:ℝ)^2)^2 ∧
      ∀ X ⊆ range N, F ≤ X.card → ∀ t ∈ Icc 1 Q, ∀ a : ℕ,
        |scaled X Y t a - scaled X Y (t.gcd (modulus J)) a| ≤ δ*X.card*Y.card := by
  let B := (N:ℝ)+(Q:ℝ)^2
  have hb : 0 < B := by unfold B;positivity
  let e := δ^2 * F * (Y.card:ℝ)^2 / B
  have he : 0 < e := by unfold e;positivity
  obtain ⟨J,hJ,hW,hX⟩ := selected hy hn hq he
  refine ⟨J,hJ,?_,?_⟩
  · change J.card * e ≤ B * Y.card at hW
    unfold e at hW
    rw [← mul_div_assoc,div_le_iff₀ hb] at hW
    change _ ≤ B^2
    apply le_of_mul_le_mul_right _ hh
    linarith only [hW]
  intro X hx hk t ht a
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]
  refine (hX X hx t ht a).trans ?_
  change B * X.card * e ≤ _
  unfold e
  rw [← mul_div_assoc,div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hk
    (show 0 ≤ B*X.card*δ^2*(Y.card:ℝ)^2 by positivity)]

end
end EchoUniform
