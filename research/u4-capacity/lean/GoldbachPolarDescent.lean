import GoldbachPolarMove

/-!
# A finite exchange procedure with exact size and complementary exclusions
-/

namespace PolarDescent
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep

def integralOn (U : Finset ℕ) (x : ℕ → ℝ) := ∀ i ∈ U, x i = 0 ∨ x i = 1

def picked (U : Finset ℕ) (x : ℕ → ℝ) := U.filter (fun i => x i = 1)

def safe (P : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (i j : ℕ) :=
  ∀ d : ℝ, 0 < d → d ≤ 1 → P (step x i j d) ≤ P x

def eitherWay (N : ℕ) (U : Finset ℕ) (P : (ℕ → ℝ) → ℝ) :=
  ∀ x, Valid N U x → ∀ i ∈ U, ∀ j ∈ U, i ≠ j → safe P x i j ∨ safe P x j i

variable {N K : ℕ} {U : Finset ℕ} {x : ℕ → ℝ} {P : (ℕ → ℝ) → ℝ}

theorem classify (h : Valid N U x) {i : ℕ} (hi : i ∈ U) (hh : i ∉ loose U x) :
    x i = 0 ∨ x i = 1 := by
  have he := h.1 i
  by_contra! e
  exact hh (mem_filter.mpr ⟨hi,lt_of_le_of_ne he.1 (Ne.symm e.1),lt_of_le_of_ne he.2 e.2⟩)

theorem last (h : Valid N U x) (hw : weight U x = K)
    (ht : (loose U x).card ≤ 1) : integralOn U x := by
  intro i hi
  apply classify h hi
  intro hf
  have hx := (mem_filter.mp hf).2
  have he (k : ℕ) (hk : k ∈ U) :
      x k = (if x k = 1 then (1:ℝ) else 0) + if k=i then x i else 0 := by
    by_cases a : k=i
    · subst k; simp [ne_of_lt hx.2]
    have hn : k ∉ loose U x := fun h => a (card_le_one.mp ht _ h _ hf)
    rcases classify h hk hn with hz|hz <;> simp [hz,a]
  have hs : (K:ℝ) = ((picked U x).card:ℝ) + x i := by
    rw [← hw,PolarStep.weight,sum_congr rfl he,sum_add_distrib,← sum_filter]
    simp [picked,hi]
  have h₁ : (picked U x).card < K := by exact_mod_cast (show ((picked U x).card:ℝ) < K by linarith)
  have h₂ : K < (picked U x).card + 1 := by
    exact_mod_cast (show (K:ℝ) < (picked U x).card + 1 by linarith)
  omega

theorem finish (ha : ∀ k ∈ U, k+k ≠ N) (hp : eitherWay N U P)
    (h : Valid N U x) (hw : weight U x = K) :
    ∃ y, Valid N U y ∧ weight U y = K ∧ integralOn U y ∧ P y ≤ P x := by
  generalize he : (loose U x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases ht : (loose U x).card ≤ 1
    · exact ⟨x,h,hw,last h hw ht,le_rfl⟩
    have aux (i j : ℕ) (hi : i ∈ loose U x) (hj : j ∈ loose U x) (hne : i ≠ j)
        (hf : PolarMove.free N U x i j) (hs : safe P x i j) :
        ∃ y, Valid N U y ∧ weight U y = K ∧ integralOn U y ∧ P y ≤ P x := by
      obtain ⟨hd,h₁,hv,hlt⟩ := PolarMove.possible h ha hi hj hne hf
      have hz := (preserve (mem_filter.mp hi).1 (mem_filter.mp hj).1 hne x
        (PolarMove.distance x i j)).trans hw
      obtain ⟨y,hy,hn,hg,hq⟩ := ih _ (hlt.trans_eq he) hv hz rfl
      exact ⟨y,hy,hn,hg,hq.trans (hs _ hd h₁)⟩
    obtain ⟨i,hi,j,hj,hne,ha',hb'⟩ := PolarMove.find h ha (not_le.mp ht)
    rcases hp x h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne with h₁|h₂
    · exact aux i j hi hj hne ha' h₁
    exact aux j i hj hi hne.symm hb' h₂

end
end PolarDescent
