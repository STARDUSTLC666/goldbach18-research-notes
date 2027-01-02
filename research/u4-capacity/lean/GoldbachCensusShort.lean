import GoldbachCensusCrop
import GoldbachCensusReserve

/-!
# A short family of simultaneous principal screens leaves too many slots
-/

namespace CensusShort
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScale CensusWindow CensusBulk CensusScreen CensusAvoid CensusCrop
  WholeEnergy FanScale FanFactor

variable {C : ℝ} {N q : ℕ} {U Q : Finset ℕ}

theorem divisor_count (h : FanGlobal.Ready (a C) N) {z : ℝ} (hz : 0 < z)
    (hu : U ⊆ large C N) (hs : ∀ x ∈ U, z < x.minFac)
    {p : ℕ} (hp : p.Prime) (hd : ∀ x ∈ U, p ∣ x) :
    U.card ≤ (primes (N / z)).card := by
  apply card_le_card_of_injOn (fun x => x/p)
  · intro x hx
    have hv := CensusBulk.contains h (hu hx)
    have hr := (Nat.mem_primesLE.mp (divisor hv hp (hd x hx)).2).2
    have hl := (hs x hx).trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.two_le (hd x hx)))
    have hw : ((x/p:ℕ):ℝ) * p ≤ N := by
      rw [mul_comm]
      exact_mod_cast (Nat.mul_div_le x p).trans (FanPool.props hv).2.1
    exact (mem_primes (by positivity)).mpr ⟨(le_div_iff₀ hz).mpr
      ((mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)).trans hw),hr⟩
  intro x hx y hy he
  exact (Nat.div_mul_cancel (hd _ hx)).symm.trans
    ((congrArg (· * p) he).trans (Nat.div_mul_cancel (hd _ hy)))

theorem canonical (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ((screens C N).card:ℝ) ≤ 24 * countScale C N := by
  filter_upwards [CensusWindow.ready hc,threshold hc,FanGlobal.ready (a C)] with N h hz hg
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hz.2.2.1
  intro p hp
  obtain ⟨hm,ht⟩ := mem_filter.mp hp
  have hpr := ((mem_primes (sqrt_nonneg _)).mp hm).2
  apply (mem_primes hz.1.le).mpr
  refine ⟨le_of_not_gt fun hl => ?_,hpr⟩
  have h₀ : bottom C N ≤ CensusScale.cut C N := by
    have hw := h.cut
    rw [left] at hw
    unfold CensusScale.cut
    linarith only [hw,h.low_pos]
  have hu : row (columns N) p ⊆ large C N := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,fun hv => (h₀.trans_lt hl).not_ge
      (he ▸ ((mem_primes h.low_pos.le).mp hv).1)⟩
  refine ht.not_ge ((divisor_count hg hz.1 hu ?_ hpr ?_).trans hz.2.2.2)
  · intro x hx
    rwa [(mem_filter.mp hx).2]
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact Nat.minFac_dvd _

theorem single (h : Ready C N) (hg : FanGlobal.Ready (a C) N)
    (hs : sqrt N ≤ bottom C N ^ 2) (hu : U ⊆ crop C N) (hq : 0 < q) (hr : (q:ℝ) ≤ sqrt N) :
    ((badSet q U).card:ℝ) ≤ 16384*tolerance C N := by
  refine le_trans (Nat.cast_le.mpr ?_) (CensusBand.multiples h)
  rcases (badSet q U).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty];exact Nat.zero_le _
  have hl := hu.trans (greater h)
  have hU := hl.trans (CensusBulk.contains hg)
  obtain ⟨p,hp,_,hpq,h₁⟩ := common hU hx
  refine divisor_count hg h.pos (show badSet q U ⊆ large C N from (filter_subset _ _).trans hl)
    (fun _ hn => CensusCrop.high h (hu (mem_filter.mp hn).1)) hp ?_
  intro n hn
  obtain ⟨r,hpr,hn,hrq,h₂⟩ := common hU hn
  by_cases he : p = r
  · rwa [he]
  have hd := ((Nat.coprime_primes hp hpr).mpr he).mul_dvd_of_dvd_of_dvd hpq hrq
  have hmul : (p:ℝ)*r ≤ q := by exact_mod_cast Nat.le_of_dvd hq hd
  have hx := mul_lt_mul h₁ h₂.le h.low_pos (Nat.cast_nonneg _)
  rw [sq] at hs
  exact (hx.not_ge (hmul.trans (hr.trans hs))).elim

theorem free_slots (h : Ready C N) (hg : FanGlobal.Ready (a C) N)
    (hs : sqrt N ≤ bottom C N ^ 2) (hq : allowed N Q) :
    ((crop C N).card:ℝ) ≤ (EchoCap.slots N Q).card +
      (Q.card:ℝ)*(16384*tolerance C N) + (blocked C N).card := by
  let S := crop C N \ blocked C N
  let U := S.filter fun x => ∀ q ∈ Q, x.Coprime q
  have hi : S ⊆ U ∪ Q.biUnion (fun q => badSet q S) := by
    intro x hx
    by_cases hh : ∀ q ∈ Q, x.Coprime q
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩)
    push Not at hh
    obtain ⟨q,hq,hn⟩ := hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hx,hn⟩⟩)
  have hh (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) : x+y ≠ N := by
    intro he
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    refine hb (mem_filter.mpr ⟨greater h hx,Or.inr ?_⟩)
    rw [show N-x=y by omega]
    exact greater h (mem_sdiff.mp hy).1
  have hu : U.card ≤ (EchoCap.slots N Q).card := by
    apply card_le_card_of_injOn (EchoCap.key N)
    · intro x hx
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      obtain ⟨hm,hn⟩ := mem_filter.mp (CensusCrop.sub C N (mem_sdiff.mp hx).1)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hm,hn,hh x x hx hx,hr⟩,rfl⟩
    intro x hx y hy he
    have h₁ := (mem_filter.mp hx).1
    have h₂ := (mem_filter.mp hy).1
    have hv := hh x y h₁ h₂
    have hx' := (mem_Ioo.mp (mem_filter.mp (CensusCrop.sub C N (mem_sdiff.mp h₁).1)).1).2
    have hy' := (mem_Ioo.mp (mem_filter.mp (CensusCrop.sub C N (mem_sdiff.mp h₂).1)).1).2
    unfold EchoCap.key at he
    omega
  have hm := (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add hu card_biUnion_le))
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hm
  rw [Nat.cast_add,Nat.cast_sum] at hv
  have hw := sum_le_sum fun q hq' => single h hg hs
    (show S ⊆ crop C N from sdiff_subset) (hq q hq').1 (hq q hq').2
  rw [sum_const,nsmul_eq_mul] at hw
  have hz := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card_sdiff_add_card (s:=crop C N) (t:=blocked C N))
  rw [Nat.cast_add] at hz
  change _ ≤ (S.card:ℝ) + _ at hz
  linarith only [hv,hw,hz]

end
end CensusShort
