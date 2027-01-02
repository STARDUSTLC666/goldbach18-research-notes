import GoldbachPrismScale

/-!
# Both sides of a swap have a simultaneous centered energy budget
-/

namespace PrismBound
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismScale ProfileDivisors PrismLift
variable {C : ℝ} {N : ℕ} {U D A : Finset ℕ}

theorem core_loss (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A →
      ((A \ PrismScale.core C N A).card:ℝ) ≤ 12*tail N := by
  filter_upwards [ready hc,FanTail.small_sum hc 2] with N h hs
  intro D A hv ht
  have hu := hs D A hv (pass ht) A (Subset.refl _)
  norm_num at hu
  rw [show C+1+2=C+3 by ring] at hu
  have hp : 0 ≤ FanScale.low (C+3) N := (Nat.cast_nonneg _).trans h.narrow
  have he := FanLoad.split hv (Subset.refl A) hp (by positivity) h.log1
  rw [FanLoad.part A (FanScale.window (C+3) N)] at he
  have hh : ((A \ PrismScale.core C N A).card:ℝ) =
      ∑ p ∈ primes (FanScale.low (C+3) N), FanLoad.load A p := by
    have hx : ((A \ PrismScale.core C N A).card:ℝ) + (PrismScale.core C N A).card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show PrismScale.core C N A ⊆ A from filter_subset _ _)
    change (A.card:ℝ) = _ + (PrismScale.core C N A).card at he
    linarith only [he,hx]
  have hl := zero_lt_one.trans_le h.log1
  rw [hh,tail,← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold FanScale.J at hu
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  linarith only [hu]

theorem prime_tail (h : Ready C N) (hs : Shape N D A) :
    ((D \ above N D).card:ℝ) ≤ tail N := by
  have hi : D \ above N D ⊆ Icc 1 (cutoff N) := by
    intro x hx
    obtain ⟨hd,hv⟩ := Finset.mem_sdiff.mp hx
    exact mem_Icc.mpr ⟨(hs.1 _ hd).1.pos,le_of_not_gt fun he => hv (mem_filter.mpr ⟨hd,he⟩)⟩
  exact (Nat.cast_le.mpr ((card_le_card hi).trans_eq (by simp))).trans h.few

theorem clean_prime (hs : Shape N D A) : clean (cutoff N) (above N D) := by
  intro x hx p hp hq hd
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have h := (Nat.prime_dvd_prime_iff_eq hp (hs.1 _ hx).1).mp hd
  omega

theorem row_range (h : Ready C N) {p : ℕ} (hp : p ∈ rows C N) :
    p.Prime ∧ cutoff N < p ∧ (p:ℝ) ≤ sqrt N := by
  obtain ⟨h₁,h₂,hp⟩ :=
    (mem_band ((Nat.cast_nonneg _).trans h.narrow) (sqrt_nonneg _)).mp hp
  exact ⟨hp,by exact_mod_cast (h.narrow.trans_lt h₁),h₂⟩

theorem clean_core (h : Ready C N) (hu : U ⊆ PrismScale.core C N A) : clean (cutoff N) U := by
  intro x hx p hp hq hd
  have hh := (row_range h (mem_filter.mp (hu hx)).2).2.1
  exact hh.not_ge ((Nat.minFac_le_of_dvd hp.two_le hd).trans hq)

theorem raw_core (h : Ready C N) (hs : Shape N D A) (hu : U ⊆ PrismScale.core C N A) :
    PrismRows.total (cutoff N) U ≤ PrismScale.price C * PrismScale.budget N * U.card := by
  have hi : U ⊆ range N :=
    fun i hx => mem_range.mpr (hs.2.1 i (mem_filter.mp (hu hx)).1).2.1
  have he := PrismRows.aggregate hi (P:=rows C N) (fun _ hp => row_range h hp)
    (fun _ hx => (mem_filter.mp (hu hx)).2) (one_le_pow₀ h.pos) h.sieve
  exact he.trans (by linarith only [mul_le_mul_of_nonneg_right h.weight (Nat.cast_nonneg (α:=ℝ) U.card)])

theorem reduce (h : Ready C N) (hv : clean (cutoff N) U)
    {k β : ℝ} (ht : PrismRows.total (cutoff N) U ≤ β * PrismScale.budget N * k) :
    (U.card:ℝ)^2 * PrismLift.load U (horizon N) ≤ 16*β * FanScale.V N * k := by
  have hk : horizon N * level N ≤ cutoff N := by rw [horizon,cutoff,← pow_succ]
  have hh := (PrismLift.budget hv hk).trans ht
  have hl := zero_lt_one.trans_le h.log1
  have hu := mul_le_mul_of_nonneg_left h.depth (mul_nonneg
    (sq_nonneg (U.card:ℝ)) (PrismLift.load_nonneg U (horizon N)))
  have he : FanScale.V N * log N = PrismScale.budget N := by
    unfold FanScale.V FanScale.J PrismScale.budget
    field_simp
  apply le_of_mul_le_mul_right _ hl
  linarith only [hu,hh,congrArg (fun r : ℝ => 16*β*r*k) he]

theorem all_subsets (h : Ready C N) (hs : Shape N D A) (hu : U ⊆ PrismScale.core C N A) :
    (U.card:ℝ) * PrismLift.load U (horizon N) ≤ 16*PrismScale.price C * FanScale.V N := by
  have hh := reduce h (clean_core h hu) (raw_core h hs hu)
  rcases U.eq_empty_or_nonempty with he|he
  · have hp : 0 ≤ PrismScale.price C * PrismScale.budget N := (by
      have ht := mul_nonneg (by positivity : (0:ℝ) ≤ 3*N)
        (show 0 ≤ ∑ p ∈ rows C N, (1:ℝ)/p from sum_nonneg fun _ _ => by positivity)
      exact ht.trans h.weight)
    have hl := zero_lt_one.trans_le h.log1
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    apply nonneg_of_mul_nonneg_left _ hl
    rw [mul_assoc,show FanScale.V N * log N = PrismScale.budget N by unfold FanScale.V FanScale.J PrismScale.budget;field_simp,
      mul_assoc]
    exact mul_nonneg (by norm_num) hp
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr he) : (0:ℝ) < U.card)
  linarith only [hh]

def coeff (C : ℝ) := 4*PrismScale.price C+360

theorem trimmed (h : Ready C N) {S B : Finset ℕ} (hs : S ⊆ range N)
    {c : ℝ} (hb : ((S \ B).card:ℝ) ≤ c * tail N) :
    PrismRows.total (cutoff N) (S \ B) ≤ 2*c*(N*tail N) := by
  have hh : sqrt N ≤ (N:ℝ) := by
    have hn : (1:ℝ) ≤ N := by exact_mod_cast h.nat
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hu : (N:ℝ)+(cutoff N:ℝ)^2 ≤ 2*N := by linarith only [h.sieve,hh]
  refine (PrismRows.large (sdiff_subset.trans hs) h.nat (one_le_pow₀ h.pos)).trans ?_
  exact (mul_le_mul hu hb (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

theorem deleted (hc : 0 ≤ C) (h : Ready C N) (hs : Shape N D A) (ht : Tests C N D A)
    (hA : ((A \ PrismScale.core C N A).card:ℝ) ≤ 12*tail N) (hk : scale N ≤ D.card) :
    ((above N D).card:ℝ)^2 * PrismLift.load (above N D) (horizon N) ≤
      16 * coeff C * FanScale.V N * D.card := by
  have hd : D ⊆ range N := fun i hi => mem_range.mpr (hs.1 _ hi).2
  have ha : A ⊆ range N := fun i hi => mem_range.mpr (hs.2.1 _ hi).2.1
  have hcore : PrismScale.core C N A ⊆ A := filter_subset _ _
  have hp := trimmed h hd (B:=above N D) (c:=1) (by rw [one_mul];exact prime_tail h hs)
  have hq := trimmed h ha hA
  have hr := raw_core h hs (U:=PrismScale.core C N A) (Subset.refl _)
  have hb := h.signs.2.1
  have hu : (PrismScale.core C N A).card ≤ D.card := (card_le_card hcore).trans_eq hs.2.2.1.symm
  have hv := hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu)
    (mul_nonneg (by unfold PrismScale.price;positivity) hb))
  have hh := h.cancel.1.trans (mul_le_mul_of_nonneg_left hk hb)
  apply reduce h (clean_prime hs)
  refine (PrismExchange.transfer hc h.log1 hs ht hcore (show above N D ⊆ D from filter_subset _ _) h.tests).trans ?_
  unfold coeff
  linarith only [hv,hp,hq,h.error,hh]

end
end PrismBound
