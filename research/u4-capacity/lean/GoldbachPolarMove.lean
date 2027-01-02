import GoldbachPolarStep

/-!
# Select an exchange respecting complementary positions
-/

namespace PolarMove
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep

def free (N : ℕ) (U : Finset ℕ) (x : ℕ → ℝ) (i j : ℕ) :=
  ∀ k ∈ U, i+k=N → k=j ∨ x k=0

def distance (x : ℕ → ℝ) (i j : ℕ) := min (1 - x i) (x j)

variable {N i j : ℕ} {U : Finset ℕ} {x : ℕ → ℝ}

theorem find (h : Valid N U x) (ha : ∀ k ∈ U, k+k ≠ N)
    (ht : 1 < (loose U x).card) :
    ∃ i ∈ loose U x, ∃ j ∈ loose U x, i ≠ j ∧ free N U x i j ∧ free N U x j i := by
  by_cases e : ∃ i ∈ loose U x, ∃ j ∈ loose U x, i+j=N
  · obtain ⟨i,hi,j,hj,he⟩ := e
    have hn := ha i (mem_filter.mp hi).1
    exact ⟨i,hi,j,hj,by omega,fun k _ h => Or.inl (by omega),fun k _ h => Or.inl (by omega)⟩
  have aux (u : ℕ) (hu : u ∈ loose U x) (v : ℕ) : free N U x u v := by
    intro k hk he
    right
    by_contra hh
    have hx := (mem_filter.mp hu).2.1
    have hy := h.2 u (mem_filter.mp hu).1 k hk he
    exact e ⟨u,hu,k,mem_filter.mpr ⟨hk,lt_of_le_of_ne (h.1 k).1 (Ne.symm hh),by linarith⟩,he⟩
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp ht
  exact ⟨i,hi,j,hj,hij,aux i hi j,aux j hj i⟩

theorem possible (h : Valid N U x) (ha : ∀ k ∈ U, k+k ≠ N)
    (hi : i ∈ loose U x) (hj : j ∈ loose U x) (hne : i ≠ j)
    (hf : free N U x i j) :
    let d := distance x i j
    let y := step x i j d
    0 < d ∧ d ≤ 1 ∧ Valid N U y ∧ (loose U y).card < (loose U x).card := by
  intro d y
  obtain ⟨ui,h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨uj,h₃,h₄⟩ := mem_filter.mp hj
  have hp : 0 < d := lt_min (sub_pos.mpr h₂) h₃
  have hl : d ≤ 1 - x i := min_le_left _ _
  have hr : d ≤ x j := min_le_right _ _
  have yi : y i = x i + d := by simp [y,step]
  have yj : y j = x j - d := by simp [y,step,hne.symm]
  have rest (k : ℕ) (a : k ≠ i) (b : k ≠ j) : y k = x k := by simp [y,step,a,b]
  have box (k : ℕ) : 0 ≤ y k ∧ y k ≤ 1 := by
    by_cases a : k=i
    · rw [a,yi];constructor <;> linarith
    by_cases b : k=j
    · rw [b,yj];constructor <;> linarith
    rw [rest k a b]
    exact h.1 k
  have dec (k : ℕ) (a : k ≠ i) : y k ≤ x k := by
    by_cases b : k=j
    · rw [b,yj];exact sub_le_self _ hp.le
    exact (rest k a b).le
  have one (k : ℕ) (hk : k ∈ U) (he : i+k=N) : y i + y k ≤ 1 := by
    rcases hf k hk he with rfl | hz
    · rw [yi,yj]
      linarith only [h.2 _ ui _ hk he]
    have hn := ha _ ui
    linarith only [dec k (by omega),hz,(box i).2]
  refine ⟨hp,hr.trans h₄.le,⟨box,?_⟩,card_lt_card ?_⟩
  · intro u hu v hv he
    by_cases a : u=i
    · subst u;exact one v hv he
    by_cases b : v=i
    · subst v;rw [add_comm];exact one u hu (by omega)
    exact (add_le_add (dec u a) (dec v b)).trans (h.2 u hu v hv he)
  constructor
  · intro k hk
    by_cases a : k=i
    · exact a.symm ▸ hi
    by_cases b : k=j
    · exact b.symm ▸ hj
    obtain ⟨h₀,hk⟩ := mem_filter.mp hk
    rw [rest k a b] at hk
    exact mem_filter.mpr ⟨h₀,hk⟩
  intro hs
  rcases le_total (1 - x i) (x j) with hl'|hr'
  · have he : d = 1 - x i := min_eq_left hl'
    linarith only [he,yi,(mem_filter.mp (hs hi)).2.2]
  have he : d = x j := min_eq_right hr'
  linarith only [he,yj,(mem_filter.mp (hs hj)).2.1]

end
end PolarMove
