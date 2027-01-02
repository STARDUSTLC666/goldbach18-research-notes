import GoldbachEchoOffsets

/-!
# Counting distinct popular integer sums across all good large primes
-/

namespace EchoSpread
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoBand EchoCritical EchoOffsets EchoShape

def gap (N y : ℕ) := y-N+(N-y)
def popular (N : ℕ) (D A : Finset ℕ) := (good N D A).biUnion (rich N D A)

variable {N p y : ℕ} {D A : Finset ℕ}

theorem distance (hy : y ∈ line N p) :
    0 < gap N y ∧ gap N y ≤ N ∧ p ∣ gap N y := by
  obtain ⟨hm,he,hne⟩ := mem_filter.mp hy
  have hh := mem_range.mp hm
  unfold gap
  refine ⟨by omega,by omega,?_⟩
  rcases le_total y N with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.modEq_iff_dvd' h).mp he
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  exact (Nat.modEq_iff_dvd' h).mp he.symm

theorem separate (h : Ready N) (D A : Finset ℕ) :
    (good N D A : Set ℕ).PairwiseDisjoint (rich N D A) := by
  intro p hp q hq hne
  refine disjoint_left.mpr fun y hp' hq' => ?_
  obtain ⟨hpos,hle,hd⟩ := distance (mem_filter.mp hp').1
  have hv := (distance (mem_filter.mp hq').1).2.2
  obtain ⟨hpr,hpN,_⟩ := h.mem (mem_filter.mp hp).1
  obtain ⟨hqr,hqN,_⟩ := h.mem (mem_filter.mp hq).1
  have hm := ((Nat.coprime_primes hpr hqr).mpr hne).mul_dvd_of_dvd_of_dvd hd hv
  have hw : (p:ℝ)*q ≤ N := by exact_mod_cast (Nat.le_of_dvd hpos hm).trans hle
  have hx : sqrt N * sqrt N < (p:ℝ)*q :=
    mul_lt_mul hpN hqN.le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.nat)) (Nat.cast_nonneg _)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hx
  exact hx.not_ge hw

theorem witness (h : Ready N) (hy : y ∈ popular N D A) :
    y < 2*N ∧ y ≠ N ∧ (D.card:ℝ) ≤ 48 * log N * count N D A y ∧
      ∃ p ∈ good N D A, ∃ k : ℕ, 0 < k ∧ k * log (log N) ≤ 16 * log N^3 ∧
        gap N y = p*k := by
  obtain ⟨p,hp,hy⟩ := mem_biUnion.mp hy
  obtain ⟨hy,hr⟩ := mem_filter.mp hy
  obtain ⟨hg,hv,hd⟩ := distance hy
  obtain ⟨k,hk⟩ := hd
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.nat
  have hl := h.hl
  refine ⟨mem_range.mp (mem_filter.mp hy).1,(mem_filter.mp hy).2.2,?_,p,hp,k,
    Nat.pos_of_ne_zero (by intro he;rw [hk,he,mul_zero] at hg;omega),?_,hk⟩
  · have ht := (div_le_iff₀ (by positivity : 0 < 12*(N:ℝ))).mp hr
    have hh := (mul_le_mul_of_nonneg_left h.many
      (Nat.cast_nonneg (α:=ℝ) D.card)).trans ht
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
    apply le_of_mul_le_mul_right _ hn
    linarith only [hh]
  have ht := (h.mem (mem_filter.mp hp).1).2.2.1
  have hm : (p:ℝ)*k ≤ N := by rw [hk] at hv;exact_mod_cast hv
  have hx := (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) k)).trans hm
  unfold width at hx
  field_simp at hx
  linarith only [hx]

theorem many (h : Ready N) (hs : Shape N D A)
    (hk : 4096 * scale N < D.card) :
    (N:ℝ) ≤ 128 * log N^2 * (popular N D A).card := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.nat
  have hl := h.hl
  have hw := h.hp
  have hd : 0 < (D.card:ℝ) :=
    lt_of_le_of_lt (by unfold scale;positivity) hk
  have hh (p : ℕ) (hp : p ∈ good N D A) : volume N ≤ 4*width N*(rich N D A p).card := by
    refine (EchoOffsets.main h hs hd hp).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.mem (mem_filter.mp hp).1).2.2.2 (by norm_num))
      (Nat.cast_nonneg _)
  have hu := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,← card_biUnion (separate h D A)] at hu
  have hc : (shell N).card ≤ (2:ℝ)*(good N D A).card := by
    exact_mod_cast (most h hs hk).le
  have h₂ := (mul_le_mul (h.enough.trans hc) h.many (by positivity) (by positivity)).trans
    (show 2*((good N D A).card:ℝ)*volume N ≤ 8*width N*(popular N D A).card by
      unfold popular
      linarith only [hu])
  field_simp at h₂
  linarith only [h₂]

end
end EchoSpread
