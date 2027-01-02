import GoldbachQuotaPair

/-!
# Budget the missing pairs along an arbitrary deletion order
-/

namespace QuotaBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair

def overhead (N : ℕ) := (9*(N:ℝ)^2*waste N + N*(3*N*sqrt N))/(2*base N^2)
def rest (N : ℕ) (D : Finset ℕ) (I : Finset Move) (μ : Move → ℝ) (x : ℕ) :=
  max 0 (1 - total N D I μ x)

variable {C : ℝ} {N k p q : ℕ} {U D A S : Finset ℕ} {tag : ℕ → ℕ} {H : Tails}
  {I : Finset Move} {μ : Move → ℝ}

theorem waste_nn (hl : 1 ≤ log (log N)) : 0 ≤ waste N := by
  have hp := log_natCast_nonneg N
  have he := zero_le_one.trans hl
  unfold waste ShiftGeometry.cost dust
  positivity

theorem small (hn : 0 < N) (hq : q ∈ moduli N) : q ≤ N := by
  have hi : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact Nat.cast_le.mp ((RootLengths.valid hq).2.trans
    (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩))

theorem bill (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A) (ht : palette N tag A)
    (ho : ordered H U) (hn : 0 < N) (hl : 1 ≤ log (log N))
    (hx : ∀ x ∈ U, x < N) (D : Finset ℕ) (hp : p ∈ moduli N) (hq : q ∈ moduli N) :
    (∑ x ∈ U, extra C N k S D tag H (p,q) x) ≤ overhead N := by
  have hc : (U.card:ℝ) ≤ N :=
    Nat.cast_le.mpr ((card_le_card (show U ⊆ range N from
      fun x hh => mem_range.mpr (hx x hh))).trans_eq (card_range N))
  have hm := ShiftAnchor.menu_size (small hn hp) (small hn hq)
  have he := QuotaWaste.count hg hk hs hu ha ht ho D p q
  unfold extra countBad overhead
  rw [← sum_div,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (p*q:ℝ)))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hm (waste_nn hl)

theorem bound (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ha : U ⊆ A) (ht : palette N tag A)
    (ho : ordered H U) (hn : 0 < N) (hl : 1 ≤ log (log N)) (hb : 0 < base N)
    (hx : ∀ x ∈ U, x < N) (hd : ∀ d ∈ D, d < N)
    (hi : I ⊆ moduli N ×ˢ moduli N) (hw : ∀ i ∈ I, 0 ≤ μ i)
    (he : ∀ x ∈ U, 1 ≤ debit C N k S D tag I μ x (H x)) :
    (∑ x ∈ U, rest N D I μ x) ≤ amount I μ * overhead N := by
  have hh (x : ℕ) (h : x ∈ U) :
      rest N D I μ x ≤ ∑ i ∈ I, μ i * extra C N k S D tag H i x := by
    apply max_le
    · apply sum_nonneg
      intro i hi'
      have := hw i hi'
      unfold extra countBad
      positivity
    rw [sub_le_iff_le_add',total,← sum_add_distrib]
    refine (he _ h).trans (sum_le_sum ?_)
    rintro ⟨p,q⟩ hi'
    obtain ⟨hp,hq⟩ := mem_product.mp (hi hi')
    rw [← mul_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pointwise (k:=k) (S:=S) (tag:=tag) (H:=H) hd (hx _ h) (small hn hp)
        (RootLengths.valid hq).2 hb) (hw _ hi'))
    simp only [mul_ite,mul_one,mul_zero,le_refl]
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm,amount,sum_mul]
  refine sum_le_sum ?_
  rintro ⟨p,q⟩ h
  obtain ⟨hp,hq⟩ := mem_product.mp (hi h)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (bill hg hk hs hu ha ht ho hn hl hx D hp hq) (hw _ h)

end
end QuotaBudget
