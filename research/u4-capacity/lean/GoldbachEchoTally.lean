import GoldbachEchoSpread

/-!
# The total number of representations among the selected exact sums
-/

namespace EchoTally
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoBand EchoPairs EchoOffsets EchoCritical EchoShape EchoSpread

def total (N : ℕ) (D A : Finset ℕ) :=
  ∑ y ∈ popular N D A, count N D A y

def localCount (N : ℕ) (D A : Finset ℕ) (p : ℕ) :=
  ∑ y ∈ rich N D A p, count N D A y

variable {N p : ℕ} {D A : Finset ℕ}

theorem decomposition (h : Ready N) (D A : Finset ℕ) :
    total N D A = ∑ p ∈ good N D A, localCount N D A p := by
  rw [total,popular,sum_biUnion (EchoSpread.separate h D A)]
  rfl

theorem bounds (h : Ready N) (hs : Shape N D A) (hp : p ∈ good N D A) :
    (D.card:ℝ)*volume N/4 ≤ width N * localCount N D A p ∧
    width N * localCount N D A p ≤ 24*((D.card:ℝ)*volume N) := by
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hd := abs_lt.mp (he N)
  have hw := h.mem hp
  have ht : p ≤ N := Nat.cast_le.mp (hw.2.2.2.trans h.short)
  have hn := h.nat
  have h₁ : 3*N*threshold N D = D.card * volume N / 4 := by
    unfold threshold
    field_simp
    ring
  have hh : 0 ≤ threshold N D := by unfold threshold volume;positivity
  have h₂ := mul_le_mul_of_nonneg_right (line_size ht) hh
  have hu : 0 ≤ localCount N D A p := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hlow (y : ℕ) (_ : y ∈ line N p) : count N D A y ≤
      (if threshold N D ≤ count N D A y then count N D A y else 0) + threshold N D := by
    split
    · exact le_add_of_nonneg_right hh
    next hf => rw [zero_add]; exact le_of_not_ge hf
  have hv := sum_le_sum hlow
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hv
  change _ ≤ localCount N D A p + _ at hv
  have h₃ := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) p)
  rw [← regroup hs] at h₃
  have h₄ : (p:ℝ)*localCount N D A p ≤ scaled A (after N D A) p N := by
    rw [regroup hs]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)) (by positivity)
  constructor
  · linarith only [hd.1,h₁,h₂,h₃,mul_le_mul_of_nonneg_right hw.2.2.2 hu]
  linarith only [hd.2,h₄,mul_le_mul_of_nonneg_right hw.2.2.1.le hu]

theorem lower (h : Ready N) (hs : Shape N D A) (hk : 4096 * scale N < D.card) :
    (D.card:ℝ)*volume N ≤ 32*log N*total N D A := by
  have hl := h.hl
  have hw := h.hp
  have hc : (shell N).card ≤ (2:ℝ)*(good N D A).card := by
    exact_mod_cast (most h hs hk).le
  have ht := sum_le_sum fun p hp => (bounds h hs (p:=p) hp).1
  rw [sum_const,nsmul_eq_mul,← mul_sum,← decomposition h] at ht
  have hb := (div_le_iff₀ (by positivity : 0 < 4*log N)).mp (h.enough.trans hc)
  have hv : 0 ≤ volume N := Nat.cast_nonneg _
  apply le_of_mul_le_mul_left _ hw
  linarith only [mul_le_mul_of_nonneg_left ht hl.le,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (D.card:ℝ)*volume N by positivity)]

theorem not_many : ∀ᶠ N : ℕ in atTop, ((shell N).card:ℝ) * log N ≤ 4 * width N := by
  have ht : Tendsto (fun N : ℕ => sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto width atTop atTop := by
    apply tendsto_atTop_mono' _ _ ht
    filter_upwards [EchoBand.ready] with N h
    exact h.wide.trans (div_le_self h.hp.le (by norm_num))
  filter_upwards [EchoBand.ready,hx.eventually pi_bounds] with N h hp
  have hm : sqrt N ≤ width N := h.wide.trans (div_le_self h.hp.le (by norm_num))
  have hh := Real.log_le_log (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.nat)) hm
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at hh
  have hd : 0 < log (width N) := by linarith only [h.log1,hh]
  have he := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show shell N ⊆ primes (width N) from sdiff_subset))
  have hu := (le_div_iff₀ hd).mp (he.trans hp.2)
  linarith only [hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (shell N).card)]

theorem upper (h : Ready N) (hi : ((shell N).card:ℝ) * log N ≤ 4*width N)
    (hs : Shape N D A) : log N * total N D A ≤ 96*((D.card:ℝ)*volume N) := by
  have ht := sum_le_sum fun p hp => (bounds h hs (p:=p) hp).2
  rw [sum_const,nsmul_eq_mul,← mul_sum,← decomposition h] at ht
  have hv : 0 ≤ volume N := Nat.cast_nonneg _
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show good N D A ⊆ shell N from filter_subset _ _))
  have hc := (mul_le_mul_of_nonneg_right hh h.hl.le).trans hi
  apply le_of_mul_le_mul_left _ h.hp
  linarith only [mul_le_mul_of_nonneg_left ht h.hl.le,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ (D.card:ℝ)*volume N by positivity)]

end
end EchoTally
