import GoldbachFreeMain

/-!
# Uniform upper bounds and the sum of all row excesses
-/

namespace FreeSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeTarget FreeMain FreeTransfer
open MarkedUniform (levelZ)

def cell (N m : ℕ) (S : Finset ℕ) (r : ℕ) (f : Rule) :=
  S.filter fun n => n % m = r ∧ f.survives (levelZ N) (n/m)

def kept (N m : ℕ) (S R : Finset ℕ) (f : ℕ → Rule) :=
  S.filter fun n => n % m ∈ R ∧ (f (n % m)).survives (levelZ N) (n/m)

theorem cards (N m : ℕ) (S R : Finset ℕ) (f : ℕ → Rule) :
    ((kept N m S R f).card:ℝ) = ∑ r ∈ R, ((cell N m S r (f r)).card:ℝ) := by
  have ht : ∀ n ∈ kept N m S R f, n % m ∈ R := fun _ hn => (mem_filter.mp hn).2.1
  have hh (r : ℕ) (hr : r ∈ R) :
      (kept N m S R f).filter (fun n => n % m = r) = cell N m S r (f r) := by
    ext n
    simp only [kept,cell,mem_filter]
    by_cases he : n % m = r <;> simp [he,hr]
  have h := sum_fiberwise_of_maps_to (g:=fun n => n % m) ht (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.symm.trans (sum_congr rfl fun r hr => by rw [hh r hr])

theorem capacity {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∀ R ⊆ range m, ∀ f : ℕ → Rule,
    ((kept N m S R f).card:ℝ) ≤ (∑ r ∈ R, charge C N m (f r)) + loss N := by
  filter_upwards [FreeTarget.energy,combined hc] with N he hw
  intro m hm hm' D A hs ht S hS R hR f
  have hz : 1 ≤ levelZ N := le_trans (by decide) he.1
  let a := fun r => Classical.choice (realise he.1 (f r))
  have hp : kept N m S R f ⊆ selected m R S := fun _ hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1⟩
  have h (n : ℕ) (hn : n ∈ kept N m S R f) : (1:ℝ) = weight hz m a n :=
    ((a (n % m)).pass hz (mem_filter.mp hn).2.2).symm
  have h₁ := (sum_congr rfl h).trans_le (sum_le_sum_of_subset_of_nonneg hp
    (fun n _ _ => FreeTransfer.nonneg hz m a n))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₁
  exact h₁.trans (hw hz m hm hm' D A hs ht R hR f a S hS)

def score (C : ℝ) (N m : ℕ) (S : Finset ℕ) (r : ℕ) (f : Rule) :=
  ((cell N m S r f).card:ℝ) - charge C N m f

theorem maximum (C : ℝ) (N m : ℕ) (S : Finset ℕ) (r : ℕ) :
    ∃ f, ∀ g, score C N m S r g ≤ score C N m S r f := by
  let t := (ExplicitCertificates.cutoff N).primesLE
  let F (v : Finset ℕ × Finset ℕ) :=
    (v.1.card:ℝ) - coeff C * MaskCapacity.base N * EulerBounds.E v.2 / m
  let T := ((S.powerset ×ˢ t.powerset).image F).filter (fun x => ∃ g, score C N m S r g = x)
  have h (g : Rule) : score C N m S r g ∈ T := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(cell N m S r g,g.bad (ExplicitCertificates.cutoff N)),
      mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        mem_powerset.mpr (filter_subset _ _)⟩,rfl⟩,g,rfl⟩
  have hn : T.Nonempty := ⟨_,h ⟨fun _ => 0,fun _ => 0,Nat.ModEq.refl _⟩⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp (T.max'_mem hn)).2
  exact ⟨f,fun g => (T.le_max' _ (h g)).trans_eq hf.symm⟩

def envelope (C : ℝ) (N m : ℕ) (S : Finset ℕ) (e : ℕ → ℝ) : Prop :=
  (∀ r, 0 ≤ e r) ∧ (∑ r ∈ range m, e r) ≤ loss N ∧
    ∀ r ∈ range m, ∀ f : Rule, ((cell N m S r f).card:ℝ) ≤ charge C N m f + e r

theorem simultaneous {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∃ e, envelope C N m S e := by
  filter_upwards [capacity hc] with N h
  intro m hm hm' D A hs ht S hS
  choose f hf using maximum C N m S
  let v (r : ℕ) := score C N m S r (f r)
  let R := (range m).filter fun r => 0 < v r
  refine ⟨fun r => max 0 (v r),fun r => le_max_left _ _,?_,?_⟩
  · have hb := h m hm hm' D A hs ht S hS R (filter_subset _ _) f
    rw [cards,← sub_le_iff_le_add',← sum_sub_distrib] at hb
    change (∑ r ∈ R, v r) ≤ loss N at hb
    rw [show (∑ r ∈ range m, max 0 (v r)) = ∑ r ∈ R, v r by
      unfold R
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      split
      next hv => exact max_eq_right hv.le
      next hv => exact max_eq_left (not_lt.mp hv)]
    exact hb
  · intro r _ g
    exact sub_le_iff_le_add'.mp ((hf r g).trans (le_max_right _ _))

end
end FreeSieve
