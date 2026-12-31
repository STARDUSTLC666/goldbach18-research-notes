import GoldbachBalanceScale

/-!
# One representative per size bin controls an entire decreasing chain
-/

namespace BalanceChain
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceScale BalanceLevels PairedAsymptotic BalanceVariation

theorem representatives (N : ℕ) (δ : ℝ) (X : ℕ → Finset ℕ) (hx : Antitone X) :
    ∃ f : ℕ → ℕ, ∀ i : ℕ,
      let T := X (f (key N δ (X i)))
      T ⊆ X i ∧ key N δ T = key N δ (X i) := by
  have hh (b : ℕ) : ∃ j : ℕ, ∀ i, key N δ (X i) = b →
      X j ⊆ X i ∧ key N δ (X j) = b := by
    let S := (X 0).powerset.filter fun U => key N δ U = b ∧ ∃ i, X i = U
    have h (i : ℕ) (hi : key N δ (X i) = b) : X i ∈ S :=
      mem_filter.mpr ⟨mem_powerset.mpr (hx (Nat.zero_le i)),hi,i,rfl⟩
    rcases eq_empty_or_nonempty S with he|he
    · exact ⟨0,fun i hi => False.elim (notMem_empty _ (he ▸ h i hi))⟩
    obtain ⟨T,ht,hmin⟩ := exists_min_image S Finset.card he
    obtain ⟨hk,j,rfl⟩ := (mem_filter.mp ht).2
    refine ⟨j,fun i hi => ⟨?_,hk⟩⟩
    rcases le_total i j with hij|hij
    · exact hx hij
    exact (eq_of_subset_of_card_le (hx hij) (hmin _ (h i hi))).symm.subset
  choose f hf using hh
  exact ⟨f,fun i => hf _ i rfl⟩

theorem cover {N : ℕ} {δ : ℝ} {X : ℕ → Finset ℕ} (h : Ready N) (hd : 0 < δ)
    (hx : Antitone X) (hu : ∀ i, scale N < (X i).card ∧ (X i).card ≤ N) :
    ∃ f : ℕ → ℕ, ∀ i : ℕ, ∃ b ∈ bins N δ, ∀ p : ℕ, p.Prime →
      variation (X i) p ≤ variation (X (f b)) p + δ := by
  obtain ⟨f,hf⟩ := representatives N δ X hx
  refine ⟨f,fun i => ⟨key N δ (X i),BalanceScale.inside h hd (hu i).1 (hu i).2,?_⟩⟩
  intro p hp
  let j := f (key N δ (X i))
  have he : X j ⊆ X i ∧ key N δ (X j) = key N δ (X i) := hf i
  have hs := close h hd (hu j).1 (hu i).1 he.2
  apply le_of_mul_le_mul_left _ ((positive h).trans (hu i).1)
  rw [mul_add]
  exact (BalanceVariation.monotone he.1 hp).trans (add_le_add le_rfl hs)

theorem chains (N b : ℕ) (X : PeelLoop.State) :
    Antitone (fun i => (PeelLoop.run N b i X).1) ∧
    Antitone (fun i => (PeelLoop.run N b i X).2) := by
  have hi (i : ℕ) : PeelLoop.run N b (i+1) X = PeelLoop.step N b (PeelLoop.run N b i X) :=
    Function.iterate_succ_apply' _ _ _
  constructor
  · apply antitone_nat_of_succ_le
    intro i
    rw [hi]
    exact (PeelFixed.decreases N b _).1
  apply antitone_nat_of_succ_le
  intro i
  rw [hi]
  exact (PeelFixed.decreases N b _).2

end
end BalanceChain
