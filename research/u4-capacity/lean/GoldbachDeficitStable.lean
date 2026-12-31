import GoldbachDeficitPair

/-!
# Two independent base progressions and a single set of exceptions through every round
-/

namespace DeficitStable
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitMoment DeficitPair DeficitLower DeficitBudget DeficitRow DeficitUniform
  DeficitTail DeficitMass PeelLoop PeelLoss PairedAsymptotic
open ProductScarce (size)

def common (N b m l : ℕ) (X : State) (u v : ℕ) (T V : Finset ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ F ⊆ both N m l, (F.card:ℝ) * η < 2 * threshold N ∧
    ∀ p ∈ both N m l, p ∉ F → ∃ R ⊆ range p, 0 ∉ R ∧ (R.card:ℝ) < η*((p:ℝ)-1) ∧
      ∀ r < p, r ≠ 0 → r ∉ R → ∀ i j : ℕ,
        (T.card:ℝ) < 4*((p:ℝ)-1)*size (fiber m u (run N b i X).1) (p,r) ∧
        (V.card:ℝ) < 4*((p:ℝ)-1)*size (fiber l v (run N b j X).2) (p,r)

theorem persist {N b m l u v : ℕ} {X : State}
    (hx : deficit N m (fiber m u (PeelFixed.limit N b X).1) < threshold N)
    (hy : deficit N l (fiber l v (PeelFixed.limit N b X).2) < threshold N) :
    common N b m l X u v (fiber m u (PeelFixed.limit N b X).1)
      (fiber l v (PeelFixed.limit N b X).2) := by
  obtain ⟨h,h₁,h₂,_⟩ := PeelFixed.greatest N b X
  have hi := persists (N:=N) h₁ h₂ h
  intro η _
  refine ⟨_,filter_subset _ _,few hx hy η,?_⟩
  intro p hp he
  obtain ⟨R,hr,hr',hs,hh⟩ := witness hp he
  refine ⟨R,hr,hr',hs,?_⟩
  intro r h₀ h₃ h₄ i j
  exact hh r h₀ h₃ h₄ _ _ (filter_subset_filter _ (hi i).1) (filter_subset_filter _ (hi j).2)

theorem paired {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b m l : ℕ, permitted N m → permitted N l →
    let X := start C N S A
    let Z := PeelFixed.limit N b X
    ∃ L ⊆ Z.1, ∃ R ⊆ Z.2, (L.card:ℝ) ≤ constant C * scale N ∧
      (R.card:ℝ) ≤ constant C * scale N ∧
      ∀ x ∈ Z.1 \ L, ∀ y ∈ Z.2 \ R,
        common N b m l X (x % m) (y % l) (fiber m (x % m) Z.1) (fiber l (y % l) Z.2) := by
  filter_upwards [DeficitTail.tail hc] with N hh
  intro D A hs ht S hS b m l hm hl X Z
  obtain ⟨_,h₁,h₂,_⟩ := PeelFixed.greatest N b X
  have hx : Z.1 ⊆ D := h₁.trans hS
  have hy : Z.2 ⊆ A := h₂.trans (filter_subset _ _)
  refine ⟨largeRows N m Z.1,filter_subset _ _,largeRows N l Z.2,filter_subset _ _,
    hh D A hs ht _ (Or.inl hx) m hm,hh D A hs ht _ (Or.inr hy) l hl,?_⟩
  intro x h₃ y h₄
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp h₃
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp h₄
  exact persist (lt_of_not_ge (fun e => hx' (mem_filter.mpr ⟨hx,e⟩)))
    (lt_of_not_ge (fun e => hy' (mem_filter.mpr ⟨hy,e⟩)))

end
end DeficitStable
