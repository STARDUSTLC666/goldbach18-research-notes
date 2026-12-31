import GoldbachFreeCoverage

/-!
# An inverse sieve that holds simultaneously for every rough subset of each row
-/

namespace FreeInverse
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeCoverage FreeTarget FreeSieve FreeMain EulerBounds MaskCapacity
open MarkedUniform (levelZ)

theorem single {C : ℝ} {N m r : ℕ} {S T : Finset ℕ} {e : ℕ → ℝ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hm : 1 ≤ m) (hr : r ∈ range m)
    (he : envelope C N m S e) (hT : T ⊆ row m S r) (hrough : rough (levelZ N) T) :
    (m.totient:ℝ)*T.card ≤ coeff C * base N * E (charged N m T) + m*e r := by
  let B := E (charged N m T)
  have hi (n : ℕ) (hn : n ∈ T) : n % m = r := (mem_filter.mp (hT hn)).2
  have h (x : ℕ) (_ : x ∈ range m) :
      (∑ n ∈ T, if m.Coprime (x+n/m) then (1:ℝ) else 0) ≤
        coeff C * base N * B / m + e r := by
    obtain ⟨f,hf,hs⟩ := chosen hi hrough x
    have hsub : T.filter (fun n => m.Coprime (x+n/m)) ⊆ cell N m S r f := by
      intro n hn
      obtain ⟨hn,hn'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp (hT hn)).1,hi n hn,hs n hn hn'⟩
    rw [sum_boole]
    refine ((Nat.cast_le.mpr (card_le_card hsub)).trans (he.2.2 r hr f)).trans
      (add_le_add ?_ le_rfl)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf
      (mul_nonneg (coeff_pos hc).le (base_nonneg hl))) (Nat.cast_nonneg _)
  have h₁ := sum_le_sum h
  rw [sum_comm] at h₁
  simp only [AveragedRow.units hm,sum_const,nsmul_eq_mul,card_range] at h₁
  rw [mul_add,mul_div_cancel₀ _ (by exact_mod_cast (show m ≠ 0 by omega) : (m:ℝ) ≠ 0),
    mul_comm (T.card:ℝ)] at h₁
  exact h₁

def uniform (C : ℝ) (N m : ℕ) (S : Finset ℕ) (e : ℕ → ℝ) : Prop :=
  (∀ r, 0 ≤ e r) ∧ (∑ r ∈ range m, e r) ≤ loss N ∧
    ∀ r ∈ range m, ∀ T ⊆ row m S r, rough (levelZ N) T →
      (m.totient:ℝ)*T.card ≤ coeff C * base N * E (charged N m T) + m*e r

theorem inverse_sieve {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∃ e, uniform C N m S e := by
  filter_upwards [simultaneous hc,ProfileSquares.asymptotics] with N h hN
  intro m hm hm' D A hs ht S hS
  obtain ⟨e,he⟩ := h m hm hm' D A hs ht S hS
  exact ⟨e,he.1,he.2.1,fun _ hr _ => single hc hN.2.1 hm hr he⟩

def active (m : ℕ) (T : Finset ℕ) := T.image (fun n => n % m)
def total (N m : ℕ) (T : Finset ℕ) :=
  ∑ r ∈ active m T, E (charged N m (row m T r))

theorem sum_bound {C : ℝ} {N m : ℕ} {S T : Finset ℕ} {e : ℕ → ℝ}
    (hm : 1 ≤ m) (he : uniform C N m S e) (hT : T ⊆ S) (hrough : rough (levelZ N) T) :
    (m.totient:ℝ)*T.card ≤ coeff C * base N * total N m T + m*loss N := by
  have ha : active m T ⊆ range m :=
    image_subset_iff.mpr fun n _ => mem_range.mpr (Nat.mod_lt n hm)
  have h (r : ℕ) (hr : r ∈ active m T) :
      (m.totient:ℝ)*(row m T r).card ≤
        coeff C * base N * E (charged N m (row m T r)) + m*e r :=
    he.2.2 r (ha hr) _ (filter_subset_filter _ hT)
      (fun n hn => hrough n (mem_filter.mp hn).1)
  have h₁ := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at h₁
  have hh : (∑ r ∈ active m T, ((row m T r).card:ℝ)) = T.card := by
    have ht : ∀ n ∈ T, n % m ∈ active m T := fun n hn => mem_image_of_mem _ hn
    simpa only [row,sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to (g:=fun n => n % m) ht (fun _ => (1:ℝ))
  rw [hh] at h₁
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg ha (fun r _ _ => he.1 r)).trans he.2.1) (Nat.cast_nonneg _)))

theorem global {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ T : Finset ℕ, T ⊆ D ∨ T ⊆ A → rough (levelZ N) T →
    (m.totient:ℝ)*T.card ≤ coeff C * base N * total N m T + m*loss N := by
  filter_upwards [inverse_sieve hc] with N h
  intro m hm hm' D A hs ht T hT hrough
  obtain ⟨_,he⟩ := h m hm hm' D A hs ht T hT
  exact sum_bound hm he (Subset.refl _) hrough

end
end FreeInverse
