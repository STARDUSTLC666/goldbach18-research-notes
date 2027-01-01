import GoldbachOrbitRules
import GoldbachFreeSieve

/-!
# Uniform one-row bounds for translates of sifted sets and for the swap itself
-/

namespace OrbitSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitCount OrbitEuler OrbitRules OrbitFilter OrbitDiscard FreeMain
  MaskCapacity ClassParameters ProfileDivisors
open MarkedUniform (levelZ)

def keep (N : ℕ) (U : Finset ℕ) (t : ℕ) (b : Bool) :=
  FreeSieve.kept N 1 U (range 1) (fun _ => rule t b)

theorem enter {N x t : ℕ} {U : Finset ℕ} {b : Bool} (hx : x ∈ U) (ha : avoids N t x b) :
    x ∈ keep N U t b := by
  refine mem_filter.mpr ⟨hx,by simp [Nat.mod_one],?_⟩
  rw [Nat.div_one]
  exact ha

theorem inclusion (N t : ℕ) (U V : Finset ℕ) (hv : ∀ y ∈ V, 0 < y ∧ y < N) :
    reached t U V ⊆ (keep N U t false ∪ keep N U t true) ∪ (dust N U ∪ tiny N t V) := by
  intro x hx
  by_cases hd : x ∈ dust N U
  · exact mem_union_right _ (mem_union_left _ hd)
  by_cases he : x ∈ tiny N t V
  · exact mem_union_right _ (mem_union_right _ he)
  have hu := (mem_filter.mp hx).1
  exact mem_union_left _ (mem_union.mpr ((OrbitFilter.cover hv hx hd he).imp (enter hu) (enter hu)))

theorem zero (N : ℕ) (U : Finset ℕ) : U ⊆ keep N U 0 false ∪ dust N U := by
  intro x hx
  by_cases hd : x ∈ dust N U
  · exact mem_union_right _ hd
  refine mem_union_left _ (enter hx ?_)
  intro p hp
  have hn : ¬ x ≡ 0 [MOD p] := fun h => clean hx hd p hp (Nat.modEq_zero_iff_dvd.mp h)
  exact ⟨hn,by simpa [residue] using hn⟩

theorem kept {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ t : ℕ, ∀ b : Bool,
      ((keep N U t b).card:ℝ) ≤ coeff C * base N * (rule t b).cost N + 11*base N := by
  filter_upwards [FreeSieve.capacity hc,ClassParameters.levels,spare] with N h hv hh
  intro D A hd ht U hu t b
  have hm : 1 ≤ level N ^ 3 := one_le_pow₀ ((one_le_pow₀ hv.1).trans hv.2.1)
  have ha := h 1 le_rfl hm D A hd ht U hu (range 1) (Subset.refl _) (fun _ => rule t b)
  rw [sum_range_one,charge,Nat.cast_one,div_one] at ha
  have he : loss N ≤ 11*base N := by
    rw [loss,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  exact ha.trans (add_le_add le_rfl he)

def kappa (C : ℝ) := 32*coeff C+30

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < kappa C := by
  have := coeff_pos hc
  unfold kappa
  positivity

theorem moved {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ V : Finset ℕ, (∀ y ∈ V, 0 < y ∧ y < N) →
      ((dust N V).card:ℝ) ≤ 2 * base N → ∀ t : ℕ, 1 ≤ t →
      ((reached t U V).card:ℝ) ≤ kappa C * base N * P t := by
  filter_upwards [kept hc,OrbitDiscard.small hc,ProfileSquares.asymptotics] with N h hs hn
  intro D A hd ht U hu V hv he t hpos
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (inclusion N t U V hv)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _)
      ((card_union_le _ _).trans (Nat.add_le_add_left (OrbitFilter.size N t V) _)))))
  push_cast at hh
  have hg := base_nonneg hn.2.1
  have hk := (coeff_pos hc).le
  have hb (b : Bool) := (h D A hd ht U hu t b).trans
    (add_le_add (mul_le_mul_of_nonneg_left (OrbitRules.cost hpos b N) (mul_nonneg hk hg)) le_rfl)
  have hp := ClassParameters.one t
  unfold kappa
  linarith only [hh,hb false,hb true,he,hs.2 D A hd ht U hu,
    le_mul_of_one_le_right hg hp,mul_nonneg (mul_nonneg hk hg) (zero_le_one.trans hp)]

theorem cardinal {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (D.card:ℝ) ≤ kappa C * base N * log N := by
  filter_upwards [kept hc,OrbitDiscard.small hc,ProfileSquares.asymptotics,
    OrbitRules.crude] with N h hs hn he
  intro D A hd ht
  have hu : D ⊆ D ∨ D ⊆ A := Or.inl (Subset.refl _)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (zero N D)).trans (card_union_le _ _))
  push_cast at hh
  have hg := base_nonneg hn.2.1
  have hb := (h D A hd ht D hu 0 false).trans
    (add_le_add (mul_le_mul_of_nonneg_left (he _) (mul_nonneg (coeff_pos hc).le hg)) le_rfl)
  unfold kappa
  linarith only [hh,hb,hs.2 D A hd ht D hu,hg,le_mul_of_one_le_right hg hn.2.1]

end
end OrbitSieve
