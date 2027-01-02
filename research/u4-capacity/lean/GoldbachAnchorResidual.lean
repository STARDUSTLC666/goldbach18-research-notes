import GoldbachAnchorDepth

/-!
# An optimum for the residual problem with no occupied deep slots
-/

namespace AnchorResidual
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine AnchorGain AnchorDepth AnchorSupply AnchorScale AnchorHoles CensusRows PrimeBand

def residual (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  Fits C N A ∧ A ⊆ rest C N

def choices (C : ℝ) (N : ℕ) :=
  (rest C N).powerset.filter (Fits C N)

def value (C : ℝ) (N : ℕ) := (choices C N).sup Finset.card

variable {C : ℝ} {N : ℕ} {A : Finset ℕ}

theorem belongs : A ∈ choices C N ↔ residual C N A := by
  simp only [choices,mem_filter,mem_powerset,residual,and_comm]

theorem size (h : residual C N A) : A.card ≤ value C N :=
  le_sup (f:=Finset.card) (belongs.mpr h)

theorem exists_best (C : ℝ) (N : ℕ) :
    ∃ A, residual C N A ∧ A.card = value C N := by
  have h₀ : ∅ ∈ choices C N := by
    apply belongs.mpr
    refine ⟨⟨⟨empty_subset _,by simp⟩,?_⟩,empty_subset _⟩
    intro q _ _
    simp [WholeEnergy.badSet]
  obtain ⟨A,ha,hmax⟩ := exists_max_image (choices C N) Finset.card ⟨∅,h₀⟩
  exact ⟨A,belongs.mp ha,le_antisymm (size (belongs.mp ha)) (Finset.sup_le hmax)⟩

theorem stable (h : residual C N A) (hv : A.card = value C N) : Stable C N A := by
  refine ⟨h.1,?_⟩
  intro B hb ht
  rw [hv]
  refine size ⟨hb,?_⟩
  intro x hx
  rcases ht x hx with ha|⟨a,ha,_,hw,r,hr,hs⟩
  · exact h.2 ha
  have hf := AnchorHoles.free hw h.1 hr hs
  have hu := (mem_band hw.pos.le (hw.pos.trans_le hw.compare).le).mp hr
  have hL := zero_lt_one.trans_le hw.log1
  have hl (t : ℝ) (hh : C+1 ≤ t) : FanScale.low t N ≤ FanScale.low (C+1) N := by
    rw [(FanScale.basic hw.log1).1,(FanScale.basic hw.log1).1]
    exact div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hw.log1 hh)
  have hp : 0 ≤ FanScale.low (C+1) N := by rw [(FanScale.basic hw.log1).1];positivity
  have hd : CensusScale.bottom a N ≤ CensusScale.cut C N :=
    (hl _ (by unfold CensusScale.a;linarith)).trans (by unfold CensusScale.cut;linarith)
  have he : (r:ℝ) ≤ CensusScale.cut C N := by
    have hh := hl (a+1) (by linarith)
    unfold CensusWindow.right at hu
    unfold CensusScale.cut
    linarith only [hh,hp,hu.2.1]
  refine mem_filter.mpr ⟨hb.1.1 hx,Or.inr ⟨?_,?_⟩⟩
  · exact fun hg => hg.2.2.not_ge (by rw [hf.1.1.2.1];exact he)
  intro hg
  refine hf.2 (mem_filter.mpr ⟨hg.1,?_⟩)
  intro hh
  exact hg.2.2.not_ge (((mem_primes hw.low_pos.le).mp hh).1.trans hd)

theorem normalize (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∃ A, residual C N A ∧ A.card = value C N ∧ ∀ x ∈ A, tidy N x := by
  filter_upwards [AnchorSupply.supply hc] with N h
  intro he
  let U := (choices C N).filter fun A => A.card = value C N
  let F := fun A : Finset ℕ => A.filter (tidy N)
  obtain ⟨A,ha,hk⟩ := exists_best C N
  obtain ⟨B,hb,hm⟩ := exists_max_image U (fun B => (F B).card)
    ⟨A,mem_filter.mpr ⟨belongs.mpr ha,hk⟩⟩
  obtain ⟨hb,hv⟩ := mem_filter.mp hb
  have hi := belongs.mp hb
  refine ⟨B,hi,hv,?_⟩
  intro y hy
  by_contra hbad
  have hl : y.minFac ≤ small N := le_of_not_gt fun hu => hbad (Or.inl hu)
  have hp := Nat.minFac_prime (mem_Ioo.mp (mem_filter.mp (hi.1.1.1 hy)).1).1.ne'
  obtain ⟨x,hx,hg⟩ := h he B hi.1 _ hp hl
  let V := insert x (B.erase y)
  have hf : Fits C N V := update hi.1 hx hy (Nat.minFac_dvd _)
  have hx' : x ∉ B.erase y := fun hu => hx.2.2.1 (mem_erase.mp hu).2
  have hs : V ⊆ rest C N := insert_subset (mem_filter.mpr
    ⟨hx.1.1,Or.inl (hx.1.2.1.le.trans hl)⟩) ((erase_subset _ _).trans hi.2)
  have hk' : V.card = value C N := by
    rw [show V = insert x (B.erase y) by rfl,card_insert_of_notMem hx',card_erase_add_one hy,hv]
  have ht := hm V (mem_filter.mpr ⟨belongs.mpr ⟨hf,hs⟩,hk'⟩)
  have hxF : x ∉ F B := fun hu => hx.2.2.1 (mem_filter.mp hu).1
  have hsub : insert x (F B) ⊆ F V := by
    intro n hn
    rcases mem_insert.mp hn with rfl|hn
    · exact mem_filter.mpr ⟨mem_insert_self _ _,Or.inr ⟨_,hl,hx.1,hg⟩⟩
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    have hne : n ≠ y := fun e => hbad (e ▸ hn')
    exact mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne,hn⟩),hn'⟩
  have hh := (card_le_card hsub).trans ht
  rw [card_insert_of_notMem hxF] at hh
  omega

end
end AnchorResidual
