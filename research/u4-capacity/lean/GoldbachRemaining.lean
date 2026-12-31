import GoldbachTauReduction
import GoldbachOptimize

/-!
# The remaining capacity estimate with a uniform frequency condition

Any subset carrying at least half the residual mass would pay for the whole
residual set if its optimized prime score were large enough. Only the case
where every such subset has a smaller score remains open.
-/

namespace RemainingCapacity
open Filter Finset Real SemiprimeReduction CharacterTransfer SwapAveraging PairedAsymptotic
  PrimeCount OneSmall TauReduction Empirical
open scoped Classical
noncomputable section

def spread (H : ℝ) (N : ℕ) (V : Finset ℕ) : Prop :=
  ∀ U ⊆ V, V.card ≤ 2*U.card → gain H N U < ell N - log (ell N)

theorem alternative {C H : ℝ} (hc : 0 ≤ C) (hh : 0 ≤ H) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ V ⊆ D ∪ A, (V.card:ℝ) ≤ M * scale N ∨ spread H N V := by
  obtain ⟨M,hm,h⟩ := Empirical.sharp hc hh
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [h] with N hn
  intro he D A hs ht V hv
  by_cases hv' : spread H N V
  · exact Or.inr hv'
  unfold spread at hv'
  push Not at hv'
  obtain ⟨U,hu,hcard,hgain⟩ := hv'
  have hb := hn he D A hs ht U (hu.trans hv) _ (feasible hh _ _) hgain
  have hc' : (V.card:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast hcard
  exact Or.inl (hc'.trans ((mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm))

def Claim (H : ℝ) (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (spread H N (residual C K k N B D A) →
          ((residual C K k N B D A).card:ℝ) ≤ M * scale N)

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) :
    Published ↔ Claim H k := by
  rw [TauReduction.exact_window hk]
  constructor
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu] with N hn
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    exact ⟨B,hB,hc',fun _ => hb⟩
  intro h C hc
  obtain ⟨K,M,hK,hM,hu⟩ := h C hc
  obtain ⟨Q,hQ,hv⟩ := alternative hc hh
  refine ⟨K,max M Q,hK,hM.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hu,hv] with N hn hr
  intro he D A hs ht
  obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
  have hsub : residual C K k N B D A ⊆ D ∪ A := fun _ hd => mem_union_left _
    (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
  refine ⟨B,hB,hc',?_⟩
  rcases hr he D A hs ht _ hsub with hq|hq
  · exact hq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (MarkedUniform.scale_nonneg N))
  exact (hb hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (MarkedUniform.scale_nonneg N))

end
end RemainingCapacity
