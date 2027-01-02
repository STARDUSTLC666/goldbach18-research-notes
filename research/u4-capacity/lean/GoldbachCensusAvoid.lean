import GoldbachCensusSieve

/-!
# A uniform estimate for conflicts with the original primes and with the pool
-/

namespace CensusAvoid
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScale CensusBulk CensusSieve FanPool ProfileDivisors ProfileTransfer
open MarkedUniform (levelZ)

def blocked (C : ℝ) (N : ℕ) :=
  (large C N).filter fun x => (N-x).Prime ∨ N-x ∈ large C N

def usable (C : ℝ) (N : ℕ) := bulk C N \ blocked C N
def penalty (C : ℝ) := 48 * FreeMain.coeff C + 590

variable {C : ℝ} {N x : ℕ}

theorem rough (hz : (levelZ N:ℝ) ≤ bottom C N)
    (hx : x ∈ large C N) {p : ℕ} (hp : p ∈ (levelZ N).primesLE) : ¬p ∣ x := by
  intro hd
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
  have h := (Nat.minFac_le_of_dvd h₂.two_le hd).trans h₁
  have hl := (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  exact (mem_filter.mp hx).2 ((mem_primes ((Nat.cast_nonneg _).trans hz)).mpr
    ⟨(Nat.cast_le.mpr h).trans hz,Nat.minFac_prime hl.ne'⟩)

theorem coverage (he : Even N) (hz : (levelZ N:ℝ) ≤ bottom C N) :
    blocked C N ⊆ FreeSieve.kept N 1 (large C N) (range 1) (fun _ => EchoSieve.rule he) ∪
      (Icc 1 (levelZ N)).image (fun n => N-n) := by
  intro x hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have hv := (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  by_cases hm : N-x ≤ levelZ N
  · exact mem_union_right _ (mem_image.mpr ⟨N-x,mem_Icc.mpr ⟨by omega,hm⟩,by omega⟩)
  refine mem_union_left _ (mem_filter.mpr ⟨hx,by simp [Nat.mod_one],?_⟩)
  rw [Nat.div_one]
  intro p hp
  refine ⟨fun h => rough hz hx hp (Nat.modEq_zero_iff_dvd.mp h),?_⟩
  intro h
  have hd : p ∣ N-x := (Nat.modEq_iff_dvd' hv.le).mp h
  rcases hy with hy|hy
  · obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact hm (((hy.eq_one_or_self_of_dvd p hd).resolve_left h₂.ne_one) ▸ h₁)
  exact rough hz hy hp hd

theorem cost (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((blocked C N).card:ℝ) ≤ (48 * FreeMain.coeff C + 2) * scale N := by
  filter_upwards [CensusSieve.point hc,FanGlobal.ready (a C),ClassParameters.levels,
    PrismScale.ready hc] with N h hf hl hn
  intro he
  have hz := at_level hf hn.nat hc hl.1 hl.2.1
  have hu := h N hn.nat (by have := hn.nat;omega) he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (coverage he hz)).trans ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)))
  rw [Nat.cast_add,Nat.card_Icc,Nat.add_sub_cancel] at hv
  have hh : levelZ N ≤ PrismScale.cutoff N :=
    ((le_self_pow₀ hl.1 (by decide : (2:ℕ) ≠ 0)).trans hl.2.1).trans
      (le_self_pow₀ hn.pos (by decide : (4:ℕ) ≠ 0))
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr hh).trans hn.few
  have hd : unitError N ≤ PrismScale.tail N := div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) (by have := hn.log1; positivity)
    (pow_le_pow_right₀ hn.log1 (by decide : 4 ≤ 5))
  linarith only [hu,hv,ht,hd,hn.cancel.2,hn.signs.1]

theorem count (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → (budget C N:ℝ) ≤
      roomIn C N (usable C N) + penalty C * scale N := by
  filter_upwards [cost hc,CensusBulk.cost hc,PrismScale.ready hc] with N h hs hn
  intro he
  have hu := Nat.cast_le (α:=ℝ) |>.mpr
    (CensusRows.remove (C:=C) (CensusBulk.sub C N) (blocked C N))
  rw [Nat.cast_add] at hu
  unfold penalty usable
  linarith only [h he,hs,hu,hn.cancel.2,hn.signs.1]

end
end CensusAvoid
