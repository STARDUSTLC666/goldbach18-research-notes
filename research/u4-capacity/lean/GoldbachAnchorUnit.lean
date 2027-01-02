import GoldbachAnchorTight

/-!
# An unused prime gives a strict enlargement
-/

namespace AnchorUnit
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorScale AnchorSupply AnchorWidths AnchorDemand AnchorLine MarkedUniform WholeEnergy CensusRows CensusWeighted

variable {C : ℝ} {N p x : ℕ} {A D : Finset ℕ}

theorem fill (hf : Fits C N A) (hp : p.Prime) (he : mult A p = ∅)
    (hx : fresh N p A x) : Fits C N (insert x A) := by
  refine ⟨insert_clean hf.1 hx,?_⟩
  intro q hq hb
  by_cases hh : x.Coprime q
  · refine le_trans (card_le_card ?_) (hf.2 q hq hb)
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_insert.mp hn).resolve_left (by rintro rfl;exact hn' hh),hn'⟩
  have hv := touches hx.1 hq hb hh
  let P := q.primeFactors.erase p
  have hg : good P := (good.factors q).sub (erase_subset _ _)
  have hd : value P ∣ q := (value_dvd (show P ⊆ q.primeFactors from erase_subset _ _)).trans
    (Nat.prod_primeFactors_dvd q)
  have hu := hf.2 _ hg.pos ((Nat.cast_le.mpr (Nat.le_of_dvd hq hd)).trans hb)
  have hs : badSet q (insert x A) ⊆ insert x (badSet (value P) A) := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    rcases mem_insert.mp hy with hh|hy
    · exact mem_insert.mpr (Or.inl hh)
    obtain ⟨r,hr,hr',hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hne : r ≠ p := by
      intro h
      have ht : y ∈ mult A p := mem_filter.mpr ⟨hy,h ▸ hr'⟩
      rw [he] at ht
      exact notMem_empty _ ht
    have hm : r ∈ P := mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hr,hd,hq.ne'⟩⟩
    have hv : r ∣ value P := dvd_prod_of_mem (fun t => t) hm
    exact mem_insert_of_mem (mem_filter.mpr ⟨hy,Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hr',hv⟩⟩)
  have hw := (card_le_card hs).trans (card_insert_le _ _)
  have hP : P.card + 1 = q.primeFactors.card := card_erase_add_one
    (Nat.mem_primeFactors.mpr ⟨hp,hv,hq.ne'⟩)
  rw [charge,hg.pf] at hu
  unfold charge
  omega

theorem occupied (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Best C N A → ∀ p : ℕ, p.Prime →
      p ≤ small N → (mult A p).Nonempty := by
  filter_upwards [AnchorSupply.supply hc] with N h
  intro he A ha p hp hr
  obtain ⟨x,hx,_⟩ := h he A ha.1 p hp hr
  by_contra hn
  have ht := ha.2 _ (fill ha.1 hp (not_nonempty_iff_eq_empty.mp hn) hx)
  rw [card_insert_of_notMem hx.2.2.1] at ht
  omega

theorem inside (hc : 0 ≤ C) (h : Ready C N) (hp : (p:ℝ) ≤ reach (C+1) N) :
    p ≤ small N := by
  have hv := h.logs hc
  have hs : reach (C+1) N ≤ width (C+1) N :=
    mul_le_mul_of_nonneg_right (by norm_num : (32:ℝ) ≤ 4096) (by positivity)
  refine Nat.cast_le (α:=ℝ) |>.mp (hp.trans (hs.trans ((low_width hc h
    (show C+1 ≤ C+2 by linarith)).trans ?_)))
  rw [small,Nat.cast_pow]
  exact le_self_pow₀ (hv.1.trans hv.2.1) (by decide)

theorem isolated (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Best C N A → ∀ p : ℕ, p.Prime →
      (p:ℝ) ≤ reach (C+1) N → (mult A p).card = 1 ∧
        ∀ x ∈ mult A p, ∀ r : ℕ, r.Prime → r ≤ small N → r ∣ x → r = p := by
  filter_upwards [AnchorScale.ready hc,occupied hc,AnchorTiny.rigid hc,AnchorSupply.supply hc]
    with N h hn ht hs
  intro he A ha p hp hl
  have hu := inside hc h hl
  have hh := ht he A (AnchorGain.stable ha) p hp hl
  refine ⟨Nat.le_antisymm hh (card_pos.mpr (hn he A ha p hp hu)),?_⟩
  intro x hx r hr hr' hd
  obtain ⟨y,hy,_⟩ := hs he A ha.1 r hr hr'
  have hx' := (mem_filter.mp hx).1
  have hf := update ha.1 hy hx' hd
  have hv : (insert y (A.erase x)).card = A.card := by
    rw [card_insert_of_notMem (fun hm => hy.2.2.1 (mem_erase.mp hm).2),card_erase_add_one hx']
  have hb : Best C N (insert y (A.erase x)) :=
    ⟨hf,fun _ hh => (ha.2 _ hh).trans_eq hv.symm⟩
  obtain ⟨z,hz⟩ := hn he _ hb p hp hu
  obtain ⟨hz,hp'⟩ := mem_filter.mp hz
  rcases mem_insert.mp hz with he|hz
  · rw [he] at hp'
    exact (hy.1.2.2 p hp ((Nat.cast_le.mpr hu).trans (AnchorRoom.minor hc h).1) hp').symm
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  exact (hne (card_le_one.mp hh z (mem_filter.mpr ⟨hz,hp'⟩) x hx)).elim

end
end AnchorUnit
