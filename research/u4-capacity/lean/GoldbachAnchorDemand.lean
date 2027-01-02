import GoldbachAnchorPack

/-!
# Extending a large feasible table to a principal swap
-/

namespace AnchorDemand
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack CensusScale CensusRows CensusBulk CensusAvoid FanScale PrimeBand

def smallHit (a : ℝ) (N : ℕ) (A : Finset ℕ) :=
  (tiny a N).biUnion (mult A)

theorem grouped (P A : Finset ℕ) (m : ℕ)
    (h : ∀ p ∈ P, (mult A p).card ≤ m) :
    (P.biUnion (mult A)).card ≤ P.card * m :=
  card_biUnion_le.trans ((sum_le_sum h).trans_eq (by simp))

theorem tiny_count {a C : ℝ} (hc : 0 ≤ C) (ha : C ≤ a) :
    ∀ᶠ N : ℕ in atTop, ∀ A, Fits C N A → ((smallHit a N A).card:ℝ) ≤ scale N := by
  filter_upwards [tiny_loss (hc.trans ha),PrismScale.ready (hc.trans ha),ProfileSquares.asymptotics]
    with N h hn hw
  intro A hA
  have hl := hw.2.1
  have hp : 1 ≤ tolerance a N := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by exact_mod_cast hw.1)) (one_le_rpow hl (hc.trans ha))
  have hf : cap C N ≤ cap a N := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl ha) (sqrt_nonneg _))
  have hi : 1 ≤ cap a N := Nat.le_floor (by simpa using hp)
  have hu : bottom a N ≤ sqrt N :=
    (FanScale.cut (show 0 ≤ CensusScale.a a by unfold CensusScale.a;linarith) hl).1
  have hv : 0 ≤ bottom a N := by unfold bottom;rw [(basic hl).1];positivity
  have hs := grouped (tiny a N) A (2*cap a N) (fun p hq => by
    obtain ⟨ht,hpr⟩ := (mem_primes hv).mp hq
    exact (quota hA hpr (ht.trans hu)).trans (by omega))
  have hm := Nat.cast_le (α:=ℝ) |>.mpr hs
  push_cast at hm
  unfold smallHit
  linarith only [h,hn.cancel.2,hm]

theorem capacity {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ A, Fits C N A → A.card ≤ (original N).card := by
  let H := 4*(C+1)+1
  filter_upwards [CensusAsymptotic.upper hc (show 4*(C+1)<H by unfold H;linarith),
    CensusExtend.factors_bound,FanSupply.errors,EchoShape.plentiful,ProfileSquares.asymptotics,
    TwistLevels.logpower 1 (4*(H+1))] with N hb hf he hp hn hl
  intro A ha
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (sizes ha)
  rw [Nat.cast_add] at hh
  have ht := zero_lt_one.trans_le hn.2.1
  have hj : J N ≤ V N := le_mul_of_one_le_left (FanScale.positive hn.1 hn.2.1).le hn.2.2.1
  have h₁ : (A.card:ℝ) ≤ (H+1)*V N := by linarith only [hh,hb,hf,he.2.2,hj]
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine h₁.trans (le_trans ?_ hp)
  change 4*(H+1)*log (log N)^1 ≤ log N at hl
  rw [pow_one] at hl
  unfold V J
  have := hn.1
  field_simp
  linarith only [hl]

theorem paired_small {a C : ℝ} (hc : 0 ≤ C) (ha : C ≤ a) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Fits C N A →
      ((paired N A).card:ℝ) ≤ penalty a * scale N := by
  filter_upwards [CensusAvoid.cost (hc.trans ha),tiny_count hc ha,PrismScale.ready (hc.trans ha)]
    with N h ht hn
  intro he A hA
  have hi : paired N A ⊆ blocked a N ∪ smallHit a N A := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    by_cases hs : x.minFac ∈ tiny a N
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hs,mem_filter.mpr ⟨hx,Nat.minFac_dvd _⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hA.1.1 hx,hs⟩,Or.inl hp⟩)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  unfold penalty
  linarith only [hv,h he,ht A hA,hn.signs.2.2]

theorem need (N : ℕ) (A : Finset ℕ) :
    (demand N A).card ≤ (factors N).card + (representations N).card + (paired N A).card := by
  have hi : demand N A ⊆ factors N ∪ representations N ∪ (paired N A).image (fun n => N-n) := by
    intro x hx
    obtain ⟨hp,hx⟩ := mem_inter.mp hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,(mem_filter.mp hp).2⟩,rfl⟩)
  exact (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))

theorem lift_all {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, PairFrequency.admissible C N →
      ∀ A, Fits C N A → B*scale N ≤ A.card →
        ∃ D, Shape N D A ∧ FanFactor.Principal C N D A := by
  obtain ⟨K,hK,h⟩ := ExplicitCertificates.representation_estimate hc
  refine ⟨1+K+penalty C,by unfold penalty FreeMain.coeff;positivity,?_⟩
  filter_upwards [h,capacity hc,CensusExtend.factors_bound,paired_small hc le_rfl,
    ProfileSquares.asymptotics,eventually_gt_atTop 1] with N hu hv hf hp hn hN
  rintro ⟨he,D,A,hs,ht⟩ T hT hl
  refine AnchorPack.lift hc hN hn.2.1 hT (Nat.cast_le (α:=ℝ) |>.mp ?_) (hv T hT)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (need N T)
  push_cast at hh
  linarith only [hh,hl,hf,hp he T hT,hu he D A hs ht]

def winner (C : ℝ) (N : ℕ) (D A : Finset ℕ) :=
  Shape N D A ∧ Tests C N D A ∧ ∀ k, CensusReserve.possible C N k → k ≤ D.card

theorem top {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, winner C N D A → Best C N A := by
  obtain ⟨K,_,hk⟩ := lift_all hc
  filter_upwards [hk,CensusRepack.extension hc,CensusRepack.large_reserve hc K]
    with N h hext hl
  rintro he D A ⟨hs,ht,hw⟩
  obtain ⟨D',U,hs',hp,hu,_⟩ := hext he D A hs ht
  have hx := hw U.card ⟨D',U,hs',hp,hs'.2.2.1⟩
  refine ⟨project hs (CensusMaximum.implies ht),?_⟩
  intro T hT
  by_contra! hh
  have hi : K*scale N ≤ T.card := (hl U hu).trans (Nat.cast_le.mpr
    (hx.trans (hs.2.2.1.le.trans hh.le)))
  obtain ⟨D₁,hs₁,hp₁⟩ := h ⟨he,D,A,hs,ht⟩ T hT hi
  exact hh.not_ge ((hw _ ⟨D₁,T,hs₁,hp₁,hs₁.2.2.1⟩).trans_eq hs.2.2.1)

end
end AnchorDemand
