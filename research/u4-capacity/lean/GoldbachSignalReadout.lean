import GoldbachSignalFree

/-!
# Uniform control on the number of incorrect decisions about free primes
-/

namespace SignalReadout
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection SignalProject SignalDecode SignalFree Restorable

def mistakes (N : ℕ) [NeZero N] (b : Bool) (D A : Finset ℕ) :=
  (predicted N b D A \ free N D A) ∪ (free N D A \ predicted N b D A)

theorem cover {N : ℕ} [NeZero N] {D A : Finset ℕ} (hs : Shape N D A) (b : Bool) :
    mistakes N b D A ⊆ errors N b D A ∪ SignalLift.losses N D := by
  intro p hp
  by_cases he : p ∈ errors N b D A
  · exact mem_union_left _ he
  apply mem_union_right
  rcases mem_union.mp hp with h|h
  · obtain ⟨hi,ho⟩ := mem_sdiff.mp h
    exact (ho ((correct hs b (mem_filter.mp hi).1 he).mp hi)).elim
  obtain ⟨hi,ho⟩ := mem_sdiff.mp h
  have hd := (free_iff.mp hi).1
  obtain ⟨hpr,hp'⟩ := hs.1 p hd
  refine mem_filter.mpr ⟨hd,fun hc => ho ?_⟩
  have hm : p ∈ points N := mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,by omega⟩,hc⟩
  exact (correct hs b (holds hs (mem_inter.mpr ⟨hi,hm⟩)) he).mpr hi

theorem small (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2*log N * (log N)^k ≤ (N:ℝ) := by
  filter_upwards [RareCut.slow (k+1) 2,eventually_ge_atTop 1] with N h hn
  rw [pow_succ] at h
  linarith only [h.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn)))]

theorem recover {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : Bool, (mistakes N b D A).card * (log N)^k ≤ 5 * (N:ℝ) := by
  filter_upwards [SignalDecode.count hc k,small k] with N h hs
  intro hz D A hd ht b
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (cover hd b)).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  have hw := hv.trans (add_le_add le_rfl (SignalLift.deleted (N:=N) le_rfl fun d hh => (hd.1 d hh).1))
  linarith only [mul_le_mul_of_nonneg_right hw (pow_nonneg (log_natCast_nonneg N) k),
    h hz D A hd ht b,hs]

end
end SignalReadout
