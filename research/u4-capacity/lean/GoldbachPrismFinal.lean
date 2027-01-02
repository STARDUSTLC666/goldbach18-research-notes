import GoldbachPrismEvents

/-!
# Simultaneous flatness on coprime families, including composite moduli
-/

namespace PrismFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismScale PrismSpectrum PrismBound PrismLift PrismKernel PrismEvents

def exceptional (N K : ℕ) (S : Finset ℕ) (t : ℕ) :=
  ∃ B ⊆ units t, 2*((K:ℝ)/log N) ≤ |delta S t B|

def outliers (N : ℕ) (D A P : Finset ℕ) :=
  P.filter fun t => exceptional N D.card D t ∨ exceptional N D.card A t

def constant (C : ℝ) := 16*(PrismBound.coeff C + PrismScale.price C)

variable {N K t : ℕ} {C : ℝ} {P D A S U : Finset ℕ}

theorem charge (h : Ready C N) (ht : t ∈ levels (horizon N)) (hs : U ⊆ S)
    (hu : clean (cutoff N) U) (hk : ((S \ U).card:ℝ) ≤ (K:ℝ)/log N)
    (he : exceptional N K S t) : ((K:ℝ)/log N)^2 ≤ excess U t := by
  obtain ⟨B,hB,hv⟩ := he
  obtain ⟨hm,hf⟩ := mem_filter.mp ht
  have hh := PrismEvents.change hs hB (mem_Icc.mp hm).1
  have hp : (K:ℝ)/log N ≤ |delta U t B| := by
    have hx := hv.trans (hh.trans (add_le_add le_rfl hk))
    rw [two_mul] at hx
    exact le_of_add_le_add_right hx
  have hl := zero_lt_one.trans_le h.log1
  have hv₁ : t ≤ cutoff N := (mem_Icc.mp hm).2.trans (PrismReturn.reach h)
  have hv₂ := PrismEvents.event hf hv₁ hu hB
  exact (pow_le_pow_left₀ (by positivity) hp 2).trans (by rw [sq_abs];exact hv₂)

theorem except_sum (h : Ready C N) (hp : P ⊆ levels (horizon N))
    (hc : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → t.Coprime u)
    (hs : Shape N D A) (hD : ((D \ above N D).card:ℝ) ≤ D.card/log N)
    (hA : ((A \ PrismScale.core C N A).card:ℝ) ≤ D.card/log N) :
    ((outliers N D A P).card:ℝ) * ((D.card:ℝ)/log N)^2 ≤
      PrismSpectrum.power (above N D) (horizon N) +
      PrismSpectrum.power (PrismScale.core C N A) (horizon N) := by
  have ha : PrismScale.core C N A ⊆ A := filter_subset _ _
  have hd : above N D ⊆ D := filter_subset _ _
  have hn (U : Finset ℕ) (t : ℕ) : 0 ≤ excess U t :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (add_le_add (PrismEvents.disjoint hp hc _) (PrismEvents.disjoint hp hc _))
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show outliers N D A P ⊆ P from
    filter_subset _ _) (fun _ _ _ => add_nonneg (hn _ _) (hn _ _)))
  apply sum_le_sum
  intro t ht
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  rcases he with he|he
  · exact (charge h (hp ht) hd (clean_prime hs) hD he).trans (le_add_of_nonneg_right (hn _ _))
  exact (charge h (hp ht) ha (clean_core h (Subset.refl _)) hA he).trans
    (le_add_of_nonneg_left (hn _ _))

theorem count (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A → scale N ≤ D.card →
      ∀ P ⊆ levels (horizon N), (∀ t ∈ P, ∀ u ∈ P, t ≠ u → t.Coprime u) →
      ((outliers N D A P).card:ℝ) ≤ constant C * log N^3/log (log N) := by
  filter_upwards [PrismScale.ready hc,core_loss hc,
    FanScale.logs.eventually (eventually_ge_atTop 4)] with N h he hL
  intro D A hs ht hk P hp hcp
  have hpos := h.signs.2.2.trans_le hk
  have hl := zero_lt_one.trans_le h.log1
  have hu := zero_lt_one.trans_le h.twice
  have hh : 12*tail N ≤ D.card/log N := by
    rw [le_div_iff₀ hl]
    refine le_trans ?_ hk
    change 4 ≤ log (log N) at hL
    have hn := h.nat
    unfold tail scale
    field_simp
    nlinarith only [hL]
  have hx := he D A hs ht
  have h₁ := (prime_tail h hs).trans (show tail N ≤ 12*tail N by
    linarith only [h.signs.1])
  have hv := except_sum h hp hcp hs (h₁.trans hh) (hx.trans hh)
  rw [PrismSpectrum.energy (PrismReturn.reach h) (clean_prime hs),
    PrismSpectrum.energy (PrismReturn.reach h) (clean_core h (A:=A) (Subset.refl _))] at hv
  have hd := deleted hc h hs ht hx hk
  have ha : PrismScale.core C N A ⊆ A := filter_subset _ _
  have hi := reduce h (clean_core h (A:=A) (Subset.refl _))
    (raw_core h hs (U:=PrismScale.core C N A) (Subset.refl _))
  have hv₀ : 0 ≤ FanScale.V N := mul_nonneg hu.le (FanScale.positive h.nat h.log1).le
  have hp₀ : 0 ≤ PrismScale.price C := by unfold PrismScale.price;positivity
  have hy := hi.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card ha).trans_eq hs.2.2.1.symm)) (by positivity))
  let j : ℝ := (outliers N D A P).card
  have hg : j*((D.card:ℝ)/log N)^2 ≤ constant C*FanScale.V N*D.card := by
    unfold constant j
    linarith only [hv,hd,hy]
  have hc' : j * scale N ≤ constant C*FanScale.V N * log N^2 := by
    have hj : 0 ≤ j := by unfold j;positivity
    refine (mul_le_mul_of_nonneg_left hk hj).trans ?_
    apply le_of_mul_le_mul_right _ hpos
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hg
    linarith only [hg]
  have hn := h.nat
  change j ≤ _
  unfold scale FanScale.V FanScale.J at hc'
  field_simp at hc' ⊢
  linarith only [hc']

theorem primes (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A → scale N ≤ D.card →
      ((outliers N D A (horizon N).primesLE).card:ℝ) ≤ constant C * log N^3/log (log N) := by
  filter_upwards [count hc] with N h
  intro D A hs ht hk
  apply h D A hs ht hk
  · intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hle⟩,hp.squarefree⟩
  intro p hp q hq hn
  exact (Nat.coprime_primes (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2).mpr hn

end
end PrismFinal
