import GoldbachBeaconSpread

/-!
# Projecting the principal problem onto the added composites
-/

namespace AnchorPack
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScreen CensusWeighted WholeEnergy FanFactor PrimeBand

def Fits (C : ℝ) (N : ℕ) (A : Finset ℕ) : Prop := clean N A ∧
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ sqrt N → (badSet q A).card ≤ charge C N q

def Best (C : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  Fits C N A ∧ ∀ B, Fits C N B → B.card ≤ A.card

def mult (A : Finset ℕ) (p : ℕ) := A.filter fun x => p ∣ x
def demand (N : ℕ) (A : Finset ℕ) :=
  original N ∩ (factors N ∪ representations N ∪ A.image (fun x => N-x))

variable {C : ℝ} {N q p : ℕ} {A B D : Finset ℕ}

theorem project (hs : Shape N D A) (ht : Principal C N D A) : Fits C N A :=
  ⟨⟨CensusRows.subset hs,fun x hx y hy => hs.2.2.2 x (mem_union_right _ hx)
    y (mem_union_right _ hy)⟩,fun _ hp hu => CensusWeighted.one hs ht hp hu⟩

theorem monotone (h : Fits C N A) (hs : B ⊆ A) : Fits C N B :=
  ⟨⟨hs.trans h.1.1,fun x hx y hy => h.1.2 x (hs hx) y (hs hy)⟩,
    fun q hp hu => (card_le_card (show badSet q B ⊆ badSet q A from
      filter_subset_filter _ hs)).trans (h.2 q hp hu)⟩

theorem equal (hp : p.Prime) (A : Finset ℕ) : mult A p = badSet p A := by
  ext n
  simp only [mult,badSet,mem_filter]
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,not_not]

theorem quota (h : Fits C N A) (hp : p.Prime) (hl : (p:ℝ) ≤ sqrt N) :
    (mult A p).card ≤ cap C N + 1 := by
  rw [equal hp]
  simpa only [charge,hp.primeFactors,card_singleton,add_comm 1] using h.2 p hp.pos hl

theorem sizes (h : Fits C N A) : A.card ≤ budget C N + (factors N).card := by
  rw [← maps h.1.1,budget,roomIn,show (factors N).card = ∑ _p ∈ factors N, (1:ℕ) by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hp⟩ := (mem_primes (sqrt_nonneg _)).mp hp
  have hu : row A p ⊆ mult A p := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,he ▸ Nat.minFac_dvd x⟩
  have hb := (card_le_card hu).trans (quota h hp hl)
  have ht := card_le_card (CensusRows.mono h.1.1 p)
  omega

theorem need_factors (hn : 1 < N) (hd : demand N A ⊆ D) (hu : D ⊆ original N)
    (hq : 0 < q) (hb : (q:ℝ) ≤ sqrt N) : SignalLift.losses q D = q.primeFactors := by
  ext p
  constructor
  · intro hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have h := (mem_filter.mp (hu hp)).2
    exact Nat.mem_primeFactors.mpr ⟨h,of_not_not (mt h.coprime_iff_not_dvd.mpr he),hq.ne'⟩
  intro hp
  obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
  have hl := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd hq hp')).trans hb
  have hv : p < N := Nat.cast_lt (α:=ℝ) |>.mp (hl.trans_lt
    (show sqrt (N:ℝ) < N by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),show (1:ℝ)<N by exact_mod_cast hn]))
  refine mem_filter.mpr ⟨hd (mem_inter.mpr ⟨mem_filter.mpr
    ⟨mem_Ioo.mpr ⟨hp.one_lt,hv⟩,hp⟩,mem_union_left _ (mem_union_left _
      ((mem_primes (sqrt_nonneg _)).mpr ⟨hl,hp⟩))⟩),?_⟩
  exact fun he => hp.coprime_iff_not_dvd.mp he hp'

theorem assemble (h : Fits C N A) (hd : demand N A ⊆ D) (hu : D ⊆ original N)
    (hk : D.card = A.card) : Shape N D A := by
  have avoid (x : ℕ) (hx : x ∈ original N \ D) (y : ℕ) (hy : y ∈ original N \ D ∪ A) :
      x+y ≠ N := by
    intro he
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    refine hn (hd (mem_inter.mpr ⟨hx,?_⟩))
    rcases mem_union.mp hy with h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,by
        rw [show N-x=y by omega];exact (mem_filter.mp (mem_sdiff.mp h).1).2⟩))
    exact mem_union_right _ (mem_image.mpr ⟨y,h,by omega⟩)
  refine ⟨?_,?_,hk,?_⟩
  · intro x hx
    obtain ⟨hm,hp⟩ := mem_filter.mp (hu hx)
    exact ⟨hp,(mem_Ioo.mp hm).2⟩
  · intro x hx
    obtain ⟨hm,hp⟩ := mem_filter.mp (h.1.1 hx)
    exact ⟨(mem_Ioo.mp hm).1,(mem_Ioo.mp hm).2,hp⟩
  intro _ x hx y hy
  rcases mem_union.mp hx with hm|hm
  · exact avoid x hm y hy
  rcases mem_union.mp hy with hr|hr
  · rw [add_comm];exact avoid y hr x hx
  exact h.1.2 x hm y hr

theorem lift (hc : 0 ≤ C) (hn : 1 < N) (hl : 1 ≤ log N) (h : Fits C N A)
    (hd : (demand N A).card ≤ A.card) (hu : A.card ≤ (original N).card) :
    ∃ D, Shape N D A ∧ Principal C N D A := by
  obtain ⟨D,hs,ht,hk⟩ := exists_subsuperset_card_eq
    (show demand N A ⊆ original N from inter_subset_left) hd hu
  refine ⟨D,assemble h hs ht hk,?_⟩
  intro q hq hb
  have hh := h.2 q hq hb
  have hT : sqrt N ≤ tolerance C N := le_mul_of_one_le_right (sqrt_nonneg _)
    (Real.one_le_rpow hl hc)
  have hw := (Nat.cast_le (α:=ℝ) |>.mpr
    (losses_prime hq (D:=D) (fun x hx => (mem_filter.mp (ht hx)).2))).trans (hb.trans hT)
  rw [gap_formula q hk,abs_le]
  refine ⟨?_,by linarith only [hw,Nat.cast_nonneg (α:=ℝ) (SignalLift.losses q A).card]⟩
  have hf := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [charge,Nat.cast_add] at hf
  rw [need_factors hn hs ht hq hb]
  change ((SignalLift.losses q A).card:ℝ) ≤ _ at hf
  have hx : (cap C N:ℝ) ≤ tolerance C N := Nat.floor_le ((sqrt_nonneg _).trans hT)
  linarith only [hx,hf]

end
end AnchorPack
