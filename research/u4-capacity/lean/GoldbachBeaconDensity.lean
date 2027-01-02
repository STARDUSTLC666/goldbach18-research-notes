import GoldbachBeaconMany
import GoldbachRareMean

/-!
# Counting exceptions including those in any progression of even multiples
-/

namespace BeaconDensity
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconNormal BeaconMany

def missed (C : ℝ) (a X : ℕ) := (Icc 1 X).filter fun N => Even N ∧ ¬clear C a N
def misses (C : ℝ) (a d X : ℕ) := (Icc 1 X).filter fun n => ¬clear C a (d*n)

variable {C M ε : ℝ}

theorem count (hc : 0 ≤ C) (hm : 0 < M) :
    ∃ a K : ℕ, 1 ≤ a ∧ ∀ X : ℕ, 1 ≤ X →
      ((missed C a X).card:ℝ) ≤ K + ((RareMean.targets X).card:ℝ) + 6*X/M := by
  obtain ⟨a,ha,h⟩ := sufficient hc M
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨a,K,ha,?_⟩
  intro X hx
  have hs : missed C a X ⊆ range K ∪ RareMean.targets X ∪ high M X := by
    intro N hn
    obtain ⟨hn,he,hu⟩ := mem_filter.mp hn
    by_cases hq : N < K
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr hq))
    by_cases hE : M < BeaconBound.ratio N
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hE⟩)
    have hw : ¬rich N := fun g => hu (hK N (le_of_not_gt hq) he (le_of_not_gt hE) g)
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    refine mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,he,?_⟩))
    unfold rich at hw
    linarith only [not_lt.mp hw,Nat.cast_nonneg (α:=ℝ) N]
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at hh
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hh'
  exact hh'.trans (add_le_add le_rfl (sparse hm hx))

theorem density (hc : 0 ≤ C) (he : 0 < ε)
    (h : ∀ᶠ X : ℕ in atTop, ((RareMean.targets X).card:ℝ) ≤ X / log X ^ (1:ℕ)) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ X : ℕ in atTop, ((missed C a X).card:ℝ) ≤ ε * X := by
  obtain ⟨a,K,ha,hk⟩ := count hc (by positivity : 0 < 18/ε)
  refine ⟨a,ha,?_⟩
  filter_upwards [h,TwistLevels.grow.eventually (eventually_ge_atTop (3/ε)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (3*K/ε)),
    ProfileSquares.asymptotics] with X hn hl hu hx
  change 3/ε ≤ log X at hl
  change 3*(K:ℝ)/ε ≤ X at hu
  rw [pow_one] at hn
  have ht : (X:ℝ)/log X ≤ X/(3/ε) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hl
  rw [div_div_eq_mul_div] at ht
  have hb := hk X hx.1
  rw [div_div_eq_mul_div] at hb
  linarith only [ht,hb,hn,(div_le_iff₀ he).mp hu]

theorem progression (hc : 0 ≤ C) (he : 0 < ε) {d : ℕ} (hd : 0 < d) (hv : Even d)
    (h : ∀ᶠ X : ℕ in atTop, ((RareMean.targets X).card:ℝ) ≤ X / log X ^ (1:ℕ)) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ X : ℕ in atTop, ((misses C a d X).card:ℝ) ≤ ε * X := by
  obtain ⟨a,ha,hh⟩ := density hc (show 0 < ε/d by positivity) h
  obtain ⟨K,hK⟩ := eventually_atTop.mp hh
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop K] with X hx
  have hi : (misses C a d X).card ≤ (missed C a (d*X)).card := by
    apply card_le_card_of_injOn (fun n => d*n)
    · intro n hn
      obtain ⟨hn,hu⟩ := mem_filter.mp hn
      obtain ⟨hl,hr⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hl,Nat.mul_le_mul_left d hr⟩,
        hv.mul_right n,hu⟩
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  refine (Nat.cast_le.mpr hi).trans ((hK _ (hx.trans (Nat.le_mul_of_pos_left X hd))).trans_eq ?_)
  rw [Nat.cast_mul]
  field_simp

end
end BeaconDensity
