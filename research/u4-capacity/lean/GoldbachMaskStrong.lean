import GoldbachMaskJoint

/-!
# All unmarked classes have many common second primes, including classes met only through an addition
-/

namespace MaskStrong
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PeelRows PeelBranch PeelFans MaskJoint MaskFull MaskCapacity PairedAsymptotic
  BranchPrune BranchPacking SparseFamily FreeCoverage FreeRich

def full (N b : ℕ) (U : Finset ℕ) (J : Marks) : Prop :=
  ∀ p ∈ AvoidScale.primes N, ∀ n : ℕ, (p,n % p) ∉ J → b < (nextPrimes N U p n).card

def long (N k : ℕ) (U : Finset ℕ) (J : Marks) : Prop :=
  ∀ p ∈ AvoidScale.primes N, ∀ n : ℕ, (p,n % p) ∉ J →
    (log N)^k < ((MassWindow.extensions N k p (row p U (n % p))).card:ℝ) ∧
      MassWindow.extensions N k p (row p U (n % p)) ⊆ nextPrimes N U p n

def bound (C : ℝ) (b : ℕ) := PeelCore.fee C b + 1

def result (C : ℝ) (N b : ℕ) (D A V : Finset ℕ) (f : Round → ℕ → ℕ)
    (U : Finset ℕ) (J : Marks) : Prop :=
  common C N D A V f (widthCost C b * base N) U J ∧ full N b U J

theorem same {p n d : ℕ} (N : ℕ) (U : Finset ℕ) (h : d % p = n % p) :
    nextPrimes N U p d = nextPrimes N U p n := by
  have he : population U p d = population U p n := by rw [as_row,as_row,h]
  unfold nextPrimes
  rw [he]

theorem main {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V f, layer C N D A V f → ∀ S ⊆ D, ∀ b : ℕ, bound C b * scale N < S.card →
    ∃ U ⊆ S, ∃ J, result C N b D A V f U J ∧
      (S.card:ℝ) ≤ U.card + bound C b * scale N := by
  filter_upwards [MaskJoint.select hc,near hc,ProfileSquares.asymptotics] with N hsel hn h
  intro D A hs ht V f hv S hS b hbig
  have he : allowance N (widthCost C b * base N) = bound C b * scale N := by
    rw [allowance,bound,PeelCore.fee,← base_scale]
    ring
  rw [← he] at hbig ⊢
  have hb := mul_nonneg (PeelBranch.positive hc b).le (base_nonneg h.2.1)
  obtain ⟨U,hU,J,hj,hh⟩ := hsel D A hs ht V f hv S hS _ hb hbig
  have hi := hj.2.1
  have hf := hn U hi.2.1 hi.2.2 b hj.2.2.2.1
  refine ⟨U,hU,J,⟨hj,?_⟩,hh⟩
  intro p hp n hmark
  obtain ⟨d,hd,heq⟩ := witness hb hj.2.2.1 hp hmark
  rw [← same N U heq]
  exact hf p hp d hd

theorem large {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V f, layer C N D A V f → ∀ S ⊆ D, ∀ k : ℕ, allowance N (expense C k * scale N) < S.card →
    ∃ U ⊆ S, ∃ J, common C N D A V f (expense C k * scale N) U J ∧ long N k U J ∧
      (S.card:ℝ) ≤ U.card + allowance N (expense C k * scale N) := by
  filter_upwards [MaskJoint.select hc,far hc] with N hsel hn
  intro he D A hs ht V f hv S hS k hbig
  have hb := mul_nonneg (PeelFans.pos hc k).le (MarkedUniform.scale_nonneg N)
  obtain ⟨U,hU,J,hj,hh⟩ := hsel D A hs ht V f hv S hS _ hb hbig
  have hi := hj.2.1
  have hf := hn he U hi.2.1 hi.2.2 k hj.2.2.2.1
  refine ⟨U,hU,J,hj,?_,hh⟩
  intro p hp n hmark
  obtain ⟨d,hd,heq⟩ := witness hb hj.2.2.1 hp hmark
  rw [← heq,← same N U heq]
  exact hf p hp d hd

end
end MaskStrong
