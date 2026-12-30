import GoldbachNearFull

/-!
# A restricted capacity statement allowing existing prime representations
-/

namespace OrientedRepair
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent PartialCover LaneBound
open scoped Classical
noncomputable section

def extended (k : ℕ → ℕ) (δ : ℕ → ℝ) (N : ℕ) (D A : Finset ℕ) :=
  D ∩ representations N = high N ∧ pureBox N (D \ high N) A ∧ lists (k N) N (δ N) D A

def bound (C : ℕ → ℝ) (k : ℕ → ℕ) (δ : ℕ → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A →
    Tests (C N) N D A → extended k δ N D A → (D.card:ℝ) ≤ B*scale N

def below (k : ℕ → ℕ) (δ : ℕ → ℝ) :=
  ∀ b : ℝ, 0 < b → ∀ᶠ N : ℕ in atTop, ell N*δ N ≤ b*k N

theorem extend {N : ℕ} {P D A : Finset ℕ} {k : ℕ → ℕ} {δ : ℕ → ℝ}
    (hp : band N (L N) P) (h : frame N P D A) (hl : lists (k N) N (δ N) D A) :
    extended k δ N D A := by
  have mark (n : ℕ) (hh : ¬(N-n).Prime ∧ ∃ p ∈ P, p ∣ N-n) : marked N n := by
    obtain ⟨hn,p,hm,hd⟩ := hh
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp p hm
    exact ⟨hn,p,h₁,h₂,h₃,h₄,hd⟩
  refine ⟨(exact_hits h).1,⟨?_,?_⟩,hl⟩
  · intro d hd
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hd
    have hh := (h.2.1 d hm).resolve_left hn
    exact ⟨hh.1,mark d hh.2⟩
  intro a ha
  exact ⟨(h.2.2 a ha).1,mark a (h.2.2 a ha).2⟩

theorem forced {C : ℕ → ℝ} {k : ℕ → ℕ} {δ : ℕ → ℝ} {c : ℝ}
    (hg : grows C) (hu : ∀ᶠ N in atTop, C N ≤ c) (hk : allowed k) (hd : below k δ)
    (h : bound C k δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
      ((representations N).card:ℝ) ≤ (1-η)*tolerance (C N) N →
      (∃ T, exactSize N M T) ∧ ∀ T, exactSize N M T →
        Far N j (Focus.scope N T (Focus.depth N M)) := by
  obtain ⟨B,hB,hb⟩ := h
  let M := Pinpoint.order (B+1)
  have hm : 1 ≤ M := by unfold M Pinpoint.order; linarith
  have hm' := zero_lt_one.trans_le hm
  refine ⟨M,hm,?_⟩
  intro j η hη
  filter_upwards [OrientedRepair.alternative hg hu hk j (show 1 ≤ B+1 by linarith) hη,
    hb,hd (1/(8*M)) (by positivity),grow.eventually (eventually_gt_atTop 0)] with N ha hb' hδ hl
  intro he hr
  refine ⟨ha.1,fun T ht => (ha.2 (δ N) hδ hr T ht).resolve_right ?_⟩
  rintro ⟨D,A,hs,h₁,h₂,h₃,hgt⟩
  have hpos : 0 ≤ scale N := by unfold scale; exact div_nonneg (by positivity) (pow_nonneg hl.le _)
  linarith only [hpos,hgt,hb' he D A hs h₁ (extend ht.1 h₂ h₃)]

theorem abundance {C : ℕ → ℝ} {k : ℕ → ℕ} {δ : ℕ → ℝ} {c : ℝ}
    (hg : grows C) (hu : ∀ᶠ N in atTop, C N ≤ c) (hk : allowed k) (hd : below k δ)
    (h : bound C k δ) (hz : PsiWindow.PrimitiveLine) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1-η)*tolerance (C N) N < ((representations N).card:ℝ) := by
  obtain ⟨M,_,hh⟩ := forced hg hu hk hd h
  filter_upwards [hh 1 η hη] with N hn
  intro he
  by_contra! hr
  obtain ⟨⟨T,hT⟩,hx⟩ := hn he hr
  exact SmoothWindow.excludes hz _ _ _ (hx T hT)

theorem from_full {C : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ᶠ N in atTop, C N ≤ c) (h : Published) (k : ℕ → ℕ) (δ : ℕ → ℝ) :
    bound C k δ := by
  obtain ⟨B,hB,hb⟩ := LaneBound.of_full h hc (extended k δ)
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,hu,grow.eventually (eventually_ge_atTop 1)] with N h₁ h₂ h₃
  exact fun he D A hs ht => h₁ he D A hs (PartialCover.compare h₃ h₂ ht)

end
end OrientedRepair
