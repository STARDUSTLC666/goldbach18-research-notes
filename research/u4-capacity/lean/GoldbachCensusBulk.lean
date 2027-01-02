import GoldbachCensusScale

/-!
# Isolating the edges with two factors below the threshold
-/

namespace CensusBulk
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusSelect CensusScale FanPool FanScale

def large (C : ℝ) (N : ℕ) := (columns N).filter fun x => x.minFac ∉ tiny C N
def both (C : ℝ) (N : ℕ) :=
  (active C N ×ˢ active C N).image (fun z => z.1*z.2)
def bulk (C : ℝ) (N : ℕ) := large C N \ both C N

variable {C : ℝ} {N x p : ℕ}

theorem columns_sub (C : ℝ) (N : ℕ) : large C N ⊆ columns N := filter_subset _ _

theorem sub (C : ℝ) (N : ℕ) : bulk C N ⊆ columns N :=
  sdiff_subset.trans (columns_sub C N)

theorem contains (h : FanGlobal.Ready (a C) N) :
    large C N ⊆ pool (a C) N := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  have hh : bottom C N < x.minFac := lt_of_not_ge fun hw =>
    he ((mem_primes h.1).mpr ⟨hw,Nat.minFac_prime (by omega)⟩)
  exact mem_core.mpr ⟨mem_Icc.mpr ⟨hl,hu.le⟩,central_of_large_minFac hl hu hp h.2.1 hh⟩

theorem prevents (h : FanGlobal.Ready (a C) N)
    (hx : x ∈ bulk C N) (hp : p.Prime) (hd : p ∣ x) (hl : (p:ℝ) ≤ CensusScale.cut C N) :
    x.minFac = p := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨_,_,_,i,j,hi,hj,hij,he,_,_⟩ := FanPool.props (contains h hx)
  have hs := (FanLoad.least hi hj hij)
  rw [he] at hs
  rw [← he] at hd
  rcases hp.dvd_mul.mp hd with hpi|hpj
  · exact hs.trans ((Nat.prime_dvd_prime_iff_eq hp hi).mp hpi).symm
  have hp' := (Nat.prime_dvd_prime_iff_eq hp hj).mp hpj
  have hj' : (j:ℝ) ≤ CensusScale.cut C N := hp' ▸ hl
  have hi' := (Nat.cast_le (α:=ℝ) |>.mpr hij).trans hj'
  have hz := (Nat.cast_nonneg (α:=ℝ) j).trans hj'
  exact (hn (mem_image.mpr ⟨(i,j),mem_product.mpr
    ⟨(mem_primes hz).mpr ⟨hi',hi⟩,(mem_primes hz).mpr ⟨hj',hj⟩⟩,he⟩)).elim

theorem cost (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (budget C N:ℝ) ≤ roomIn C N (bulk C N) + 588*PrismScale.tail N := by
  filter_upwards [threshold hc,tiny_loss hc,ProfileSquares.asymptotics] with N h ht hn
  have hb : ((both C N).card:ℝ) ≤ 576*PrismScale.tail N := by
    refine le_trans ?_ (active_loss hc hn.1 hn.2.1 h.2.2.1)
    have he := card_image_le (s:=active C N ×ˢ active C N)
      (f:=fun z : ℕ × ℕ => z.1*z.2)
    rw [card_product] at he
    rw [sq,both]
    exact_mod_cast he
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (discard C N (columns N) (tiny C N))
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (CensusRows.remove (C:=C) (columns_sub C N) (both C N))
  rw [Nat.cast_add,Nat.cast_mul] at h₁
  rw [Nat.cast_add] at h₂
  change (budget C N:ℝ) ≤ (roomIn C N (large C N):ℝ) + _ at h₁
  unfold bulk
  linarith only [h₁,h₂,ht,hb]

end
end CensusBulk
