import GoldbachHalf

/-!
# Count each missed addition at most once and require an actual matching label
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows TagCover
open scoped Classical
noncomputable section

def residue (N q : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) (D A : Finset ℕ) :=
  (contact N q (tagged N P (free N D A)) A).filter fun a =>
    ¬ (N-a).Prime ∧ ¬ joined N P R a

theorem refinement {N q : ℕ} {P D A : Finset ℕ} {R : ℕ → Finset ℕ}
    (hs : Shape N D A)
    (hv : ∀ p ∈ P, p.primeFactors ⊆ (ProfileDivisors.small N).primesLE) :
    (residue N q P R D A).card ≤ loss N P R A := by
  have sub : residue N q P R D A ⊆ P.biUnion (fun p => miss N p (R p) A) := by
    intro a ha
    obtain ⟨hm,hn,hj⟩ := mem_filter.mp ha
    obtain ⟨ha',d,hd,he⟩ := contact_iff.mp hm
    obtain ⟨hf,p,hp,hg⟩ := mem_filter.mp hd
    have h₁ := (hs.1 d (mem_sdiff.mp hf).1).2
    have h₂ := (hs.2.1 a ha').2.1
    have h₃ := ((same_divisors h₁ h₂ he).2 p (hv p hp)).mp hg
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨(mem_at h₂.le).mpr ⟨ha',h₃⟩,hn,
      fun hv' => hj ⟨p,hp,h₃,hv'⟩⟩⟩
  unfold loss
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

theorem unique_bound {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, 1 ≤ q → q ≤ level N →
      ∀ P R, NeighborRows.admissible N P R →
        ∀ K H : ℝ, edges P R ≤ K*L N*ell N → ((loops P R).card:ℝ) ≤ H*ell N →
        (D.card:ℝ) ≤ (excess N P D A).card + ((residue N q P R D A).card:ℝ) +
          (B+32*coeff C*(4*K+2*H)+269)*scale N := by
  obtain ⟨B,hB,h⟩ := ExplicitCertificates.active_estimate hc
  refine ⟨B,hB,?_⟩
  filter_upwards [h,sparse hc,visible,CrossCover.valid,NeighborRows.entries,
    ProfileSquares.asymptotics] with N hb h₀ hv ht hen hn
  intro he D A hs hu q hq hl P R hp K H hk hh
  let X := tagged N P (free N D A)
  let Z := residue N q P R D A ∪ P.image (fun p => N-p)
  let Y := A \ Z
  have hx : X ⊆ free N D A := filter_subset _ _
  have hy : Y ⊆ A := sdiff_subset
  have hj : ∀ d ∈ X, ∀ a ∈ Y, label N q d = label N q a → joined N P R a := by
    intro d hd a ha heq
    obtain ⟨ha',hz⟩ := mem_sdiff.mp ha
    by_contra hj
    apply hz
    by_cases hn' : (N-a).Prime
    · obtain ⟨hf,p,hp',hg⟩ := mem_filter.mp hd
      have h₁ := (hs.1 d (mem_sdiff.mp hf).1).2
      have h₂ := (hs.2.1 a ha').2.1
      have h₃ := ((same_divisors h₁ h₂ heq).2 p (hv P hp.1 p hp')).mp hg
      have he' := (hn'.eq_one_or_self_of_dvd p h₃).resolve_left (hp.1 p hp').1.ne_one
      exact mem_union_right _ (mem_image.mpr ⟨p,hp',by omega⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨contact_iff.mpr ⟨ha',d,hd,heq⟩,hn',hj⟩)
  have hs' := h₀ he D A hs hu q hq hl X Y (hx.trans sdiff_subset) hy P R hp hj
    (K*ell N) (H*ell N) (by linarith only [hk]) hh
  have h₁ : (D.card:ℝ) = (excess N P D A).card + (X.card:ℝ) + (active N D A).card := by
    exact_mod_cast (show D.card = (excess N P D A).card + X.card + (active N D A).card by
      rw [show (excess N P D A).card + X.card = (free N D A).card from
        card_sdiff_add_card_eq_card hx,free,card_sdiff_add_card_eq_card (show active N D A ⊆ D from filter_subset _ _)])
  have h₂ : (D.card:ℝ) ≤ Y.card + ((residue N q P R D A).card:ℝ) + P.card := by
    have ha : A ⊆ Y ∪ Z := fun a ha => by
      by_cases h' : a ∈ Z
      · exact mem_union_right _ h'
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h'⟩)
    rw [hs.2.2.1,add_assoc]
    exact_mod_cast (card_le_card ha).trans ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))
  have h₃ := hen P (ht P P hp.1 hp.1).1
  have h₄ : base N ≤ scale N := by
    rw [← base_scale]
    exact le_mul_of_one_le_left (base_nonneg hn.2.1) hn.2.2.1
  have h₅ : ell N * base N = scale N := base_scale _
  rw [← h₅] at h₄ ⊢
  have h₆ := hb he D A hs hu
  rw [← h₅] at h₃ h₆
  linarith only [h₁,h₂,h₃,h₄,h₆,hs']

end
end PartialCover
