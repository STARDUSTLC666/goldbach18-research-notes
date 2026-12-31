import GoldbachTauCut

/-!
# The part left open by the divisor estimate

The only use of the new estimate in the reverse implications is the uniform
bound on the discarded set. No test is imposed on a modified swap.
-/

namespace TauReduction
open Filter Finset Real CharacterTransfer SwapAveraging SemiprimeReduction PairedAsymptotic
  OneSmall DivisorMoments TauCut PrimeCount
open scoped Classical
noncomputable section

def light (N : ℕ) (S : Finset ℕ) := S.filter fun n => tau (N-n) < threshold N

theorem split {N : ℕ} {D A S : Finset ℕ} (h : S ⊆ D ∪ A) :
    (S.card:ℝ) ≤ (light N S).card + ((large N (D ∪ A)).card:ℝ) := by
  have hs : S ⊆ light N S ∪ large N (D ∪ A) := by
    intro n hn
    rcases lt_or_ge (tau (N-n)) (threshold N) with hu|hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hu⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h hn,hu⟩)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

def FreeClaim : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((light N (Restorable.free N D A)).card:ℝ) ≤ M*scale N

theorem exact_free : Published ↔ FreeClaim := by
  rw [ExplicitCertificates.exact_free]
  constructor
  · intro h C hc
    obtain ⟨M,hm,hu⟩ := h C hc
    refine ⟨M,hm,?_⟩
    filter_upwards [hu] with N hn
    intro he D A hs ht
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (hn he D A hs ht)
  intro h C hc
  obtain ⟨M,hm,hu⟩ := h C hc
  obtain ⟨K,hk,hv⟩ := TauCut.upper hc
  refine ⟨M+K,by positivity,?_⟩
  filter_upwards [hu,hv] with N hn hr
  intro he D A hs ht
  have hsub : Restorable.free N D A ⊆ D ∪ A :=
    fun _ hd => mem_union_left _ (Restorable.free_iff.mp hd).1
  rw [add_mul]
  exact (split hsub).trans (add_le_add (hn he D A hs ht) (hr he D A hs ht))

def residual (C K : ℝ) (k N : ℕ) (B D A : Finset ℕ) :=
  light N (WindowReduction.rest C K k N B D A)

def Claim (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        ((residual C K k N B D A).card:ℝ) ≤ M * scale N

theorem rest_sub {C K : ℝ} {k N : ℕ} {B D A : Finset ℕ} :
    WindowReduction.rest C K k N B D A ⊆ Restorable.free N D A :=
  sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))

theorem exact_window {k : ℕ} (hk : 1 ≤ k) : Published ↔ Claim k := by
  rw [WindowReduction.exact_window hk]
  constructor
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu] with N hn
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    exact ⟨B,hB,hc',(Nat.cast_le.mpr (card_filter_le _ _)).trans hb⟩
  intro h C hc
  obtain ⟨K,M,hK,hM,hu⟩ := h C hc
  obtain ⟨U,hU,hv⟩ := TauCut.upper hc
  refine ⟨K,M+U,hK,by positivity,?_⟩
  filter_upwards [hu,hv] with N hn hr
  intro he D A hs ht
  obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
  have hsub : WindowReduction.rest C K k N B D A ⊆ D ∪ A :=
    fun _ hd => mem_union_left _ (Restorable.free_iff.mp (rest_sub hd)).1
  rw [add_mul]
  exact ⟨B,hB,hc',(split hsub).trans (add_le_add hb (hr he D A hs ht))⟩

theorem restrictions {C K : ℝ} {k N d : ℕ} {B D A : Finset ℕ}
    (hl : 1 ≤ log N) (hll : 1 ≤ ell N) (hs : Shape N D A)
    (hd : d ∈ residual C K k N B D A) :
    d ∈ Restorable.free N D A ∧ tau (N-d) < threshold N ∧
      tau (N-d) < log N ^ ((189:ℝ)/100) ∧ ((N-d).primeFactors.card:ℝ) < cutoff N := by
  obtain ⟨hr,ht⟩ := mem_filter.mp hd
  have hf := rest_sub hr
  have hn := (hs.1 _ (Restorable.free_iff.mp hf).1).2
  exact ⟨hf,ht,ht.trans (TauCut.shape hl hll).2,TauCut.count hn ht⟩

end
end TauReduction
