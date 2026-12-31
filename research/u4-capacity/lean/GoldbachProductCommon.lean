import GoldbachProductGrowth

/-!
# Common exceptional residues and deletion of specified prime moduli
-/

namespace ProductCommon
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductPersist ProductThreshold ProductScarce PeelLoop PeelLoss
  PairedAsymptotic ProductGrowth

theorem witness {N b k p : ℕ} {X : State} (hp : p ∈ throughout N b k X) :
    ∃ R ⊆ range p, R.card < k ∧ ∀ i j r : ℕ, r < p → r ≠ 0 → r ∉ R →
      FreeRich.demand N p < (k:ℝ) *
        min (size (run N b i X).1 (p,r)) (size (run N b j X).2 (p,r)) := by
  rw [exactly] at hp
  have hc := (mem_filter.mp hp).2
  obtain ⟨h,h₁,h₂,_⟩ := PeelFixed.greatest N b X
  have hi := persists (N:=N) h₁ h₂ h
  refine ⟨_,filter_subset _ _,hc,?_⟩
  intro i j r hr he hn
  by_contra! hu
  exact hn (nested (hi i).1 (hi j).2 p (mem_filter.mpr ⟨mem_range.mpr hr,he,hu⟩))

def away (N b k t : ℕ) (X : State) :=
  (throughout N b k X).filter fun p => t < p ∧ ¬p ∣ N

theorem outside {N : ℕ} (hn : 1 ≤ N) (b k t : ℕ) (X : State) :
    ((throughout N b k X).card:ℝ) ≤ (away N b k t X).card + (t:ℝ) + 2*log N := by
  have hsub : throughout N b k X ⊆ away N b k t X ∪ Icc 1 t ∪ N.primeFactors := by
    intro p hp
    have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    by_cases hd : p ∣ N
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,Nat.ne_of_gt hn⟩)
    refine mem_union_left _ ?_
    rcases lt_or_ge t p with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h,hd⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨hpr.pos,h⟩)
  have hh := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hd : N.divisors.card ≤ N := by
    have hi : N.divisors ⊆ Icc 1 N := fun _ h =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h)⟩
    simpa using card_le_card hi
  have hτ := Real.log_le_log ((by positivity : (0:ℝ) < (2:ℝ)^N.primeFactors.card).trans_le
    (WindowIncidence.divisors hn)) (show DivisorMoments.tau N ≤ N from Nat.cast_le.mpr hd)
  have hw := WindowIncidence.log_count hn
  unfold WindowIncidence.number at hw
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at h₁
  linarith only [h₁,hτ,hw,log_natCast_nonneg N]

theorem distant {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b : ℕ, constant C b * scale N < S.card → ∀ t : ℕ,
    let X := start C N S A
    exp (sqrt (log N / log (log N))/2048 - 1) - 1 - t - 2*log N < (away N b 2 t X).card ∧
    exp (log N/log (log N)/exp 20/2048 - 1) - 1 - t - 2*log N <
      (away N b (width N) t X).card := by
  filter_upwards [two hc,growing hc,eventually_ge_atTop 1] with N ht hg hn
  intro D A hs hh S hS b hb t X
  have h₁ := ht D A hs hh S hS b hb
  have h₂ := hg D A hs hh S hS b hb
  unfold number at h₁ h₂
  unfold X
  constructor
  · linarith only [h₁,outside hn b 2 t (start C N S A)]
  linarith only [h₂,outside hn b (width N) t (start C N S A)]

end
end ProductCommon
