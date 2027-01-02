import GoldbachCensusBand
import GoldbachCensusBulk

/-!
# The surplus from prime rows when there are no individual tests
-/

namespace CensusCrop
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale CensusRows CensusScale CensusWindow CensusBand CensusSelect

def crop (C : ℝ) (N : ℕ) := (columns N).filter fun x =>
  x.minFac ∉ primes (left C N)

variable {C : ℝ} {N p : ℕ}

theorem sub (C : ℝ) (N : ℕ) : crop C N ⊆ columns N := filter_subset _ _

theorem high (h : Ready C N) {x : ℕ} (hx : x ∈ crop C N) : left C N < x.minFac := by
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  have hl := (mem_Ioo.mp (mem_filter.mp hx).1).1
  exact lt_of_not_ge fun he => hn ((mem_primes h.pos.le).mpr ⟨he,Nat.minFac_prime hl.ne'⟩)

theorem greater (h : Ready C N) : crop C N ⊆ CensusBulk.large C N := by
  intro x hx
  refine mem_filter.mpr ⟨sub C N hx,?_⟩
  intro hp
  exact (high h hx).not_ge (((mem_primes h.low_pos.le).mp hp).1.trans h.cut)

theorem members (h : Ready C N) : dense C N ⊆ factors N := by
  intro p hp
  obtain ⟨_,hm,hp⟩ := (mem_band h.pos.le (h.pos.trans_le h.compare).le).mp hp
  exact (mem_primes (sqrt_nonneg _)).mpr ⟨hm.trans h.range,hp⟩

theorem pair (h : Ready C N) (hp : p ∈ dense C N) :
    (mates C N).card ≤ (row (crop C N) p).card := by
  have hr := h.pos.trans_le h.compare
  obtain ⟨hl,hu,hpr⟩ := (mem_band h.pos.le hr.le).mp hp
  apply card_le_card_of_injOn (fun q => p*q)
  · intro q hq
    have ht := Real.sqrt_nonneg (N:ℝ)
    obtain ⟨hm,hx,hq⟩ := (mem_band ht (ht.trans h.large.1)).mp hq
    have h₁ : p ≤ q := Nat.cast_le.mp ((hu.trans h.range).trans hm.le)
    have he := FanLoad.least hpr hq h₁
    have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.nat
    have h₂ : p*q < N := by
      have hv := (le_div_iff₀ (by positivity : 0 < 2*right C N)).mp hx
      have hb := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) q)
      apply Nat.cast_lt (α:=ℝ) |>.mp
      rw [Nat.cast_mul]
      linarith only [hv,hb,hn]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,he⟩
    · exact mem_filter.mpr ⟨mem_Ioo.mpr
        ⟨hpr.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos),h₂⟩,
        Nat.not_prime_mul hpr.ne_one hq.ne_one⟩
    rw [he]
    exact fun hh => hl.not_ge ((mem_primes h.pos.le).mp hh).1
  exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hpr.pos he

theorem surplus (hc : 0 ≤ C) (h : Ready C N) :
    (budget C N:ℝ) + J N / 256 ≤ (crop C N).card := by
  have hT : 0 ≤ tolerance C N := by have := h.log1;unfold tolerance;positivity
  have hb : (cap C N:ℝ) ≤ tolerance C N := Nat.floor_le hT
  let g := fun p => ((row (crop C N) p).card:ℝ) -
    (min (cap C N) (row (crop C N) p).card:ℕ)
  have hn (p : ℕ) : 0 ≤ g p :=
    sub_nonneg.mpr (Nat.cast_le.mpr (min_le_right _ _))
  have ha (p : ℕ) (hp : p ∈ dense C N) : tolerance C N ≤ g p := by
    have hx := (many hc h).trans (Nat.cast_le.mpr (pair h hp))
    have hu := (Nat.cast_le (α:=ℝ) |>.mpr
      (min_le_left (cap C N) (row (crop C N) p).card)).trans hb
    unfold g
    linarith only [hx,hu]
  have ht := (sum_le_sum ha).trans
    (sum_le_sum_of_subset_of_nonneg (members h) (fun p _ _ => hn p))
  unfold g at ht
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,maps (sub C N)] at ht
  change _ ≤ _ - (roomIn C N (crop C N):ℝ) at ht
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (discard C N (columns N) (primes (left C N)))
  rw [Nat.cast_add,Nat.cast_mul] at hd
  change (budget C N:ℝ) ≤ (roomIn C N (crop C N):ℝ) + _ at hd
  have hs := mul_le_mul (left_cost h) hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (left_cost h))
  have hh := mul_le_mul_of_nonneg_right (CensusBand.rows h) hT
  linarith only [ht,hd,hs,hh,(identity (C:=C) h.nat h.log1).1,
    FanScale.positive h.nat h.log1]

end
end CensusCrop
