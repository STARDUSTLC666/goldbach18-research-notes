import GoldbachRareSurvivors

/-!
# Pointwise bounds at every even shift, with its own Euler factor
-/

namespace RareShift
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open FreeTarget DeficitClean ClassParameters FreeMain MaskCapacity PrimeFamilies
  ProfileDivisors
open MarkedUniform (levelZ)

def rule {y : ℕ} (he : Even y) : Rule :=
  ⟨fun _ => 0,fun _ => y,(Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp he)).symm⟩

def contact (N y : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  (y-x).Prime ∨ y-x ∈ A ∨ (x < y ∧ ∀ p ∈ (levelZ N).primesLE, ¬p ∣ y-x)

def touched (N y : ℕ) (A U : Finset ℕ) := U.filter (contact N y A)

theorem cost {y : ℕ} (hy : 1 ≤ y) (he : Even y) (N : ℕ) :
    (rule he).cost N ≤ P y := by
  apply ClassParameters.mono (good.factors y)
  intro p hp
  obtain ⟨hp,hh⟩ := mem_filter.mp hp
  have ht : 0 ≡ y [MOD p] := hh
  exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,
    Nat.modEq_zero_iff_dvd.mp ht.symm,by omega⟩

theorem other {C : ℝ} {N x y : ℕ} {A : Finset ℕ}
    (ha : FreeCoverage.rough (levelZ N) (A \ omitted C N A)) (ha' : ∀ a ∈ A, 2 ≤ a)
    (h : contact N y A x) (ho : y-x ∉ omitted C N A) :
    x < y ∧ ∀ p ∈ (levelZ N).primesLE, ¬p ∣ y-x := by
  rcases h with hp|hm|hr
  · have ht := hp.pos
    have hb : levelZ N < y-x := lt_of_not_ge fun hh =>
      ho (mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨ht,hh⟩)))
    refine ⟨by omega,?_⟩
    intro p hq hd
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hq
    exact (hl.trans_lt hb).ne ((hp.eq_one_or_self_of_dvd p hd).resolve_left hp'.ne_one)
  · have hn := ha' _ hm
    exact ⟨by omega,ha _ (mem_sdiff.mpr ⟨hm,ho⟩)⟩
  exact hr

theorem cover {N y : ℕ} {C : ℝ} {A U : Finset ℕ} (he : Even y) (ha' : ∀ a ∈ A, 2 ≤ a)
    (ha : FreeCoverage.rough (levelZ N) (A \ omitted C N A))
    (hu : FreeCoverage.rough (levelZ N) (U \ omitted C N A)) :
    touched N y A U ⊆ FreeSieve.kept N 1 U (range 1) (fun _ => rule he) ∪
      (omitted C N A ∪ (omitted C N A).image fun x => y-x) := by
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  by_cases hf : x ∈ omitted C N A
  · exact mem_union_right _ (mem_union_left _ hf)
  by_cases hg : y-x ∈ omitted C N A
  · have hxy : x ≤ y := by
      rcases hc with h|h|h
      · have := h.pos
        omega
      · have := ha' _ h
        omega
      exact h.1.le
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨y-x,hg,by omega⟩))
  obtain ⟨hxy,hr⟩ := other ha ha' hc hg
  refine mem_union_left _ (mem_filter.mpr ⟨hx,by simp [Nat.mod_one],?_⟩)
  rw [Nat.div_one]
  intro p hp
  exact ⟨fun h => hu _ (mem_sdiff.mpr ⟨hx,hf⟩) p hp (Nat.modEq_zero_iff_dvd.mp h),
    fun h => hr p hp ((Nat.modEq_iff_dvd' hxy.le).mp h)⟩

def expense (C : ℝ) (N y : ℕ) :=
  coeff C * base N * P y + 21 * SliceTail.err N

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ y : ℕ, 1 ≤ y → Even y →
        ((touched N y A U).card:ℝ) ≤ expense C N y := by
  filter_upwards [FreeSieve.capacity hc,DeficitClean.rough hc,DeficitClean.size hc,
    ClassParameters.levels,BalanceLevels.eventually_ready] with N h hr hs hv hn
  intro D A hd ht U hu y hy he
  have hm : 1 ≤ level N ^ 3 := one_le_pow₀ ((one_le_pow₀ hv.1).trans hv.2.1)
  have ha := h 1 le_rfl hm D A hd ht U hu (range 1) (Subset.refl _) (fun _ => rule he)
  rw [sum_range_one,charge,Nat.cast_one,div_one] at ha
  have hb := cover he (fun a h => (hd.2.1 a h).1)
    (hr D A hd A (Or.inr (Subset.refl _))) (hr D A hd U hu)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hb).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)))
  push_cast at hh
  have hc' := mul_le_mul_of_nonneg_left (cost hy he N)
    (mul_nonneg (coeff_pos hc).le (base_nonneg hn.hl))
  have hl : loss N = 11*SliceTail.err N := by unfold loss SliceTail.err; ring
  unfold expense
  linarith only [hh,ha,hc',hl,hs D A hd ht]

end
end RareShift
