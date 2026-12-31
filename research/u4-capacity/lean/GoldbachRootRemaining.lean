import GoldbachRootReduction

/-!
# Exact reduction with full-range matching constraints on the diffuse residual set
-/

namespace RootRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths PackingMenu RootPacking RootReduction PairedAsymptotic OneSmall TauReduction

def caseBound (C M : ℝ) (N : ℕ) (D A Z : Finset ℕ) : Prop :=
  ∃ P, packed C N D A P ∧
    ∃ I ⊆ moduli N, I.Nonempty ∧ ∃ J ⊆ moduli N, J.Nonempty ∧
      (hard C N (both N P I J Z) A → ((both N P I J Z).card:ℝ) ≤ M * scale N)

theorem recover {C M : ℝ} {N : ℕ} {D A Z : Finset ℕ}
    (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) (hz : Z ⊆ D)
    (hb : caseBound C M N D A Z) :
    (Z.card:ℝ) ≤ (max 1344 M + 1342) * scale N := by
  obtain ⟨P,hp,I,hi,h₁,J,hj,h₂,hh⟩ := hb
  have hv : both N P I J Z ⊆ D := (filter_subset _ _).trans ((filter_subset _ _).trans hz)
  have hF := MarkedUniform.scale_nonneg N
  rw [add_mul]
  refine (retained hl hll hp hz hi h₁ hj h₂).trans (add_le_add ?_ le_rfl)
  rcases alternative hl hll hp hv with h|h
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hF)
  exact (hh h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)

def Claim (H : ℝ) (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (RemainingCapacity.spread H N (residual C K k N B D A) →
          PatternRemaining.diffuse N (residual C K k N B D A) →
          ChoiceRemaining.diffuse N (residual C K k N B D A) →
          caseBound C M N D A (residual C K k N B D A))

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) :
    Published ↔ Claim H k := by
  rw [ChoiceRemaining.exact_remaining hh hk]
  constructor
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu,RootPacking.simultaneous hc,eventually_ge_atTop 1] with N hn hm hN
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    refine ⟨B,hB,hc',?_⟩
    intro h₁ h₂ h₃
    obtain ⟨P,hp⟩ := hm D A hs ht
    have hi : (moduli N).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor
      (by rw [Nat.cast_one]; exact Real.le_sqrt_of_sq_le (by simpa using
        (Nat.cast_le (α:=ℝ) |>.mpr hN)))⟩⟩
    refine ⟨P,hp,moduli N,Subset.refl _,hi,moduli N,Subset.refl _,hi,fun _ => ?_⟩
    have hsub : both N P (moduli N) (moduli N) (residual C K k N B D A) ⊆
        residual C K k N B D A := (filter_subset _ _).trans (filter_subset _ _)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hb h₁ h₂ h₃)
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,max 1344 M + 1342,hK,by positivity,?_⟩
    filter_upwards [hu,ProfileSquares.asymptotics] with N hn hN
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    have hz : residual C K k N B D A ⊆ D :=
      fun _ hd => (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
    exact ⟨B,hB,hc',fun h₁ h₂ h₃ => recover hN.2.1 hN.2.2.1 hz (hb h₁ h₂ h₃)⟩

end
end RootRemaining
