import GoldbachPatternTransfer

/-!
# Joint event counts with one additive error per modulus
-/


namespace PatternEvent
open Filter Finset Real PatternTransfer PatternLaw PatternAtoms ClassCapacity CleanRows
  ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer PairedAsymptotic MaskCapacity
open scoped Classical
noncomputable section

def budget (C : ℝ) (N : ℕ) := 128 * coeff C * volume N

theorem nonneg {C : ℝ} {N : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ log N) : 0 ≤ budget C N :=
  mul_nonneg (mul_nonneg (by norm_num) (coeff_pos hc).le)
    (mul_nonneg (base_nonneg hl) (log_natCast_nonneg N))

theorem retained {C : ℝ} {N q : ℕ} {W R : Finset ℕ} {E : Finset Label}
    (hr : regular C N q R) (hw : legal N q W) (he : E ⊆ space q W) :
    ((event N q W E R).card:ℝ) ≤ budget C N * prob q W E := by
  have hs : event N q W E R ⊆ E.biUnion (fun v => PatternAtoms.fiber N q W v R) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨_,h₂,mem_filter.mpr ⟨h₁,rfl⟩⟩
  have h : ((event N q W E R).card:ℝ) ≤ ∑ v ∈ E, ((PatternAtoms.fiber N q W v R).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  rw [prob,mul_sum]
  exact h.trans (sum_le_sum fun v hv => (hr W hw).2 v (he hv))

/-- A condition on valid labels suffices. All other elements are charged
to the same exceptional set, regardless of the size of E. -/
theorem cover {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    ∀ E ⊆ space q W, ∀ U ⊆ D ∪ A, (∀ n ∈ U, sample N q W n ∈ space q W → sample N q W n ∈ E) →
    (U.card:ℝ) ≤ budget C N * prob q W E + 534 * unitError N := by
  filter_upwards [PatternTransfer.uniform hc] with N hn
  intro he D A hs ht q hq hQ W hw E hE U hu hall
  obtain ⟨R,_,hl,hr⟩ := hn he D A hs ht q hq hQ
  have sub : U ⊆ event N q W E R ∪ ((D ∪ A) \ R) := by
    intro n h
    by_cases h' : n ∈ R
    · exact mem_union_left _ (mem_filter.mpr ⟨h',hall n h ((hr W hw).1 n h')⟩)
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu h,h'⟩)
  refine le_trans ?_ (add_le_add (retained hr hw hE) hl)
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

theorem count {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    ∀ E ⊆ space q W, ((event N q W E (D ∪ A)).card:ℝ) ≤
      budget C N * prob q W E + 534 * unitError N := by
  filter_upwards [cover hc] with N hn
  intro he D A hs ht q hq hQ W hw E hE
  exact hn he D A hs ht q hq hQ W hw E hE _ (filter_subset _ _) fun _ h _ => (mem_filter.mp h).2

theorem small_mass {C K p : ℝ} {N : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hp : log N * p ≤ K * log (log N)) :
    budget C N * p ≤ 128 * coeff C * K * scale N := by
  rw [← base_scale,budget,volume]
  have h := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 128 by norm_num) (coeff_pos hc).le) (base_nonneg hl))
  linarith only [h]

theorem rare {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ W : Finset ℕ, legal N q W →
    ∀ E ⊆ space q W, ∀ K : ℝ, log N * prob q W E ≤ K * log (log N) →
    ∀ U ⊆ D ∪ A, (∀ n ∈ U, sample N q W n ∈ space q W → sample N q W n ∈ E) →
    (U.card:ℝ) ≤ (128 * coeff C * K + 534) * scale N := by
  filter_upwards [cover hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht q hq hQ W hw E hE K hk U hu hf
  rw [add_mul]
  exact (h he D A hs ht q hq hQ W hw E hE U hu hf).trans (add_le_add
    (small_mass hc hn.2.1 hk) (mul_le_mul_of_nonneg_left
      (ClassInterval.unit_le hn.2.1 hn.2.2.1) (by norm_num)))

end
end PatternEvent
