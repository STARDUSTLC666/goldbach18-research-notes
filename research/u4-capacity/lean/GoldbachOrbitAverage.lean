import GoldbachOrbitSieve
import GoldbachOrbitHigh

/-!
# Uniform control of all off-diagonal terms for each translated family
-/

namespace OrbitAverage
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSieve OrbitCount OrbitEuler OrbitGroup MaskCapacity ClassParameters

theorem general {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ V : Finset ℕ, (∀ y ∈ V, 0 < y ∧ y < N) →
      ((OrbitDiscard.dust N V).card:ℝ) ≤ 2 * base N → ∀ m : ℕ, 1 ≤ m →
      (m.totient:ℝ) * (links m U V).card ≤ 36*kappa C * (N:ℝ) * base N := by
  filter_upwards [moved hc,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht U hu V hv he m hm
  have hl : ∀ x ∈ U, x < N := by
    intro x hx
    rcases hu with hu | hu
    · exact (hs.1 x (hu hx)).2
    exact (hs.2.1 x (hu hx)).2.1
  have hp := mul_nonneg (positive hc).le (base_nonneg hn.2.1)
  have hi := OrbitCount.count (m:=m) hl hv
  have hj := sum_le_sum (s:=steps m N)
    (fun j hj => h D A hs ht U hu V hv he (j*m) (Nat.mul_pos (mem_Icc.mp hj).1 hm))
  rw [← mul_sum] at hj
  have hk := hi.trans (mul_le_mul_of_nonneg_left hj (by norm_num))
  refine (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (budget (N:=N) hm) hp]

theorem pairs {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m : ℕ, 1 ≤ m →
      (m.totient:ℝ) * (cross N m U).card ≤ 36*kappa C * (N:ℝ) * base N := by
  filter_upwards [general hc,OrbitDiscard.small hc] with N h hu
  intro D A hs ht U hU
  have hv : ∀ p ∈ original N, 0 < p ∧ p < N :=
    fun _ hp => ⟨(mem_filter.mp hp).2.pos,(mem_Ioo.mp (mem_filter.mp hp).1).2⟩
  exact h D A hs ht U hU _ hv ((Nat.cast_le.mpr (OrbitFilter.original_dust N)).trans hu.1)

theorem internal {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ V : Finset ℕ, V ⊆ D ∨ V ⊆ A →
      ∀ m : ℕ, 1 ≤ m →
      (m.totient:ℝ) * (links m U V).card ≤ 36*kappa C * (N:ℝ) * base N := by
  filter_upwards [general hc,OrbitDiscard.small hc] with N h hu
  intro D A hs ht U hU V hV
  have hv : ∀ p ∈ V, 0 < p ∧ p < N := by
    intro p hp
    rcases hV with hV|hV
    · exact ⟨(hs.1 p (hV hp)).1.pos,(hs.1 p (hV hp)).2⟩
    exact ⟨lt_of_lt_of_le (by decide) (hs.2.1 p (hV hp)).1,(hs.2.1 p (hV hp)).2.1⟩
  exact h D A hs ht U hU _ hv (hu.2 D A hs ht V hV)

theorem units {N : ℕ} [NeZero N] {D A : Finset ℕ} (hs : Shape N D A) :
    |((D ∩ SignalPrime.primes N).card:ℝ) - D.card| ≤ 2*log N := by
  have hu : D ⊆ (D ∩ SignalPrime.primes N) ∪ SignalLift.losses N D := by
    intro p hp
    obtain ⟨hpr,hp'⟩ := hs.1 p hp
    by_cases hh : p.Coprime N
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hpr.pos,by omega⟩,hh⟩,hpr⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hh⟩)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (Nat.cast_le.mpr (card_le_card inter_subset_left)))]
  linarith only [hv,SignalLift.deleted (N:=N) le_rfl (D:=D) fun d hd => (hs.1 d hd).1]

theorem smaller {m N : ℕ} [NeZero m] [NeZero N] (hd : m ∣ N)
    (ξ : DirichletCharacter ℂ N) : (m.totient:ℝ) ≤ N.totient := by
  have hh := card_le_univ (family hd ξ)
  rw [OrbitGroup.size,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hh
  exact_mod_cast hh

end
end OrbitAverage
