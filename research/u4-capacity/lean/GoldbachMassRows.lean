import GoldbachMassWindow

/-!
# An exceptional mass bound across all occupied unit classes of one modulus
-/

namespace MassRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeCoverage FreeInverse FreeThreshold FreeMain MaskCapacity PairedAsymptotic MassWindow
open MarkedUniform (levelZ)

def sparse (N k m : ℕ) (S : Finset ℕ) (r : ℕ) : Prop :=
  ((extensions N k m (row m S r)).card:ℝ) ≤ (log N)^k

def bad (N k m : ℕ) (S : Finset ℕ) :=
  S.filter fun n => m.Coprime (n % m) ∧ sparse N k m S (n % m)

def cost (C : ℝ) (k : ℕ) := coeff C * MassWindow.rate k + 5

theorem one {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 1 ≤ m → m ≤ N →
    ∀ S : Finset ℕ, rough (levelZ N) S → ∀ e, FreeInverse.uniform C N m S e →
    ∀ k : ℕ, ∀ r ∈ active m (bad N k m S),
      (m.totient:ℝ)*(row m (bad N k m S) r).card ≤ cost C k * scale N + m*e r := by
  filter_upwards [trim,ProfileSquares.asymptotics] with N ht h
  intro he m hm hm' S hs e hu k r hr
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
  have hbad := (mem_filter.mp hn).2.2
  obtain ⟨T,hT,h₁,h₂⟩ := ht he k m hm hm' (row m S (n % m)) hbad
  have h₃ := hu.2.2 (n % m) (mem_range.mpr (Nat.mod_lt n hm)) T hT
    (fun _ hx => hs _ (mem_filter.mp (hT hx)).1)
  have h₄ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (coeff_pos hc).le (base_nonneg h.2.1))
  have h₅ : coeff C * base N * (MassWindow.rate k * log (log N)) =
      coeff C * MassWindow.rate k * scale N := by rw [← base_scale]; ring
  rw [h₅] at h₄
  have hi : row m (bad N k m S) (n % m) ⊆ row m S (n % m) :=
    filter_subset_filter _ (filter_subset _ _)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card hi)) (Nat.cast_nonneg m.totient)).trans ?_
  unfold cost
  linarith only [h₁,h₃,h₄]

theorem sum {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 1 ≤ m → m ≤ N →
    ∀ S : Finset ℕ, rough (levelZ N) S → ∀ e, FreeInverse.uniform C N m S e →
    ∀ k : ℕ, ((bad N k m S).card:ℝ) ≤ (cost C k + 440) * scale N := by
  filter_upwards [one hc,totient_uniform,ProfileSquares.asymptotics] with N ho hφ h
  intro he m hm hm' S hs e hu k
  let B := bad N k m S
  have hi : active m B ⊆ (range m).filter m.Coprime := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hm),(mem_filter.mp hn).2.1⟩
  have ha : ((active m B).card:ℝ) ≤ m.totient :=
    Nat.cast_le.mpr (card_le_card hi)
  have h₁ := sum_le_sum (ho he m hm hm' S hs e hu k)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have hh : (∑ r ∈ active m B, ((row m B r).card:ℝ)) = B.card := by
    have ht : ∀ n ∈ B, n % m ∈ active m B := fun n hn => mem_image_of_mem _ hn
    simpa only [row,sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to (g:=fun n => n % m) ht (fun _ => (1:ℝ))
  rw [hh] at h₁
  have h₃ : 0 ≤ cost C k * scale N := by
    have := coeff_pos hc
    exact mul_nonneg (by unfold cost MassWindow.rate; positivity) (MarkedUniform.scale_nonneg _)
  have h₄ : 0 ≤ loss N := by
    have := zero_le_one.trans h.2.1
    unfold loss
    positivity
  have hp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  apply le_of_mul_le_mul_left _ hp
  rw [add_mul,mul_add]
  refine h₁.trans (add_le_add (mul_le_mul_of_nonneg_right ha h₃) ?_)
  have h₂ := (sum_le_sum_of_subset_of_nonneg (hi.trans (filter_subset _ _))
    (fun r _ _ => hu.1 r)).trans hu.2.1
  refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m)).trans
    ((mul_le_mul_of_nonneg_right (hφ m hm hm') h₄).trans ?_)
  rw [mul_right_comm, mul_comm _ (m.totient:ℝ)]
  exact mul_le_mul_of_nonneg_left (tail h.2.1 h.2.2.1) hp.le

theorem exceptional {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → rough (levelZ N) S →
    ∀ k : ℕ, ((bad N k m S).card:ℝ) ≤ (cost C k + 440) * scale N := by
  filter_upwards [sum hc,FreeInverse.inverse_sieve hc,ClassParameters.levels,
    ProfileSquares.asymptotics] with N h₁ h₂ hv h
  intro he m hm hm' D A hs ht S hS hr k
  have h₃ : m ≤ N := (Nat.le_mul_of_pos_left _ (one_le_pow₀ hv.1)).trans
    (FreeTail.small h.1 hv.1 hv.2.1 hm')
  obtain ⟨e,hu⟩ := h₂ m hm hm' D A hs ht S hS
  exact h₁ he m hm h₃ S hr e hu k

end
end MassRows
