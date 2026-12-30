import GoldbachRepair

/-!
# Location of all selected integers after oriented repair
-/

namespace OrientedRepair
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests
  RestrictedStock FineScale PairedBound CharacterTransfer ResidueSwap SmoothStock
  SwapAveraging SemiprimeReduction ShortStock LocalWeight TwistBoost TwistStats
  MarkedSwap TagCover MaskCapacity SmoothWindow SmoothTransfer
open scoped Classical
noncomputable section

def frame (N : ℕ) (P S T : Finset ℕ) :=
  high N ⊆ S ∧
  (∀ d ∈ S, d ∈ high N ∨ primeBox N d ∧ ¬(N-d).Prime ∧ ∃ p ∈ P, p ∣ N-d) ∧
  (∀ a ∈ T, productBox N a ∧ ¬(N-a).Prime ∧ ∃ p ∈ P, p ∣ N-a)

theorem exact_hits {N : ℕ} {P S T : Finset ℕ} (h : frame N P S T) :
    S ∩ representations N = high N ∧ covers N P (S \ high N) ∧ covers N P T := by
  refine ⟨Subset.antisymm ?_ (subset_inter h.1 (high_sub N)),?_,fun a ha => (h.2.2 a ha).2.2⟩
  · intro d hd
    obtain ⟨hd',hr⟩ := mem_inter.mp hd
    exact (h.2.1 d hd').resolve_right (fun ht => ht.2.1 (mem_filter.mp hr).2)
  intro d hd
  obtain ⟨hd',hr⟩ := mem_sdiff.mp hd
  exact ((h.2.1 d hd').resolve_left hr).2.2

def event (N : ℕ) (C : ℝ) (P : Finset ℕ) :=
  ∃ D A, Shape N D A ∧ Tests C N D A ∧ frame N P D A ∧
    P.card * MaskCapacity.base N ≤ 17179869184*D.card

theorem flexible {N : ℕ} {C H E : ℝ} {U : ℕ → Prop} {A D : Finset ℕ}
    {P : Finset ℕ} {u : ℕ → ℝ} {v : ℝ}
    (hn : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (hg : 100000*L N ≤ root N) (hsmall : 320000000000*ell N ≤ L N)
    (hcap : A.card*L N^2 ≤ 16*ell N*N)
    (h : Supply N U E A D) (ha' : ∀ n ∈ A, productBox N n)
    (hd' : ∀ n ∈ D, primeBox N n)
    (hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hsupp : ∀ n : ℕ, 2*n ≤ N → u n ≠ 0 → ¬(N-n).Prime ∧ ∃ p ∈ P, p ∣ N-n)
    (hclose : close (root N) (H) A D u (fun n => u n*v))
    (hm : 6*H + ((representations N).card:ℝ) ≤ mass A u)
    (he : root N/100 ≤ H)
    (ht : 15*H + 1 + ((representations N).card:ℝ) ≤ tolerance C N) :
    ∃ S T, Shape N S T ∧ Tests C N S T ∧ frame N P S T ∧
      mass A u / 2 ≤ (S.card:ℝ) := by
  have hv' (n : ℕ) : u n*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu n).1 hv.1,(mul_le_of_le_one_right (hu n).1 hv.2).trans (hu n).2⟩
  have hsafe (n : ℕ) (h' : n ∈ A) (h₀ : u n ≠ 0) : RoundRepair.safe N n := by
    obtain ⟨h₁,h₂,h₃⟩ := h.products n h'
    exact ⟨h₁,h₂,h₃,(hsupp n h₂.le h₀).1⟩
  obtain ⟨S,T,hs,hS,hR,hT,hy,hh⟩ := OrientedRepair.lift hn hl hg hsmall
    hcap h.primes hu hv' hsafe he hm hclose
  refine ⟨S,T,hs,fun q _ χ hq => (hh q χ hq).trans ht,⟨hR,?_,?_⟩,hy⟩
  · intro n h'
    rcases mem_union.mp (hS h') with h'|h'
    · obtain ⟨hD,hw⟩ := mem_filter.mp h'
      exact Or.inr ⟨hd' n hD,hsupp n (hd' n hD).2 (left_ne_zero_of_mul hw)⟩
    exact Or.inl h'
  · intro n h'
    obtain ⟨hA,hw⟩ := mem_filter.mp (hT h')
    exact ⟨ha' n hA,hsupp n (h.products n hA).2.1.le hw⟩

end
end OrientedRepair
