import GoldbachEchoShape

/-!
# Primes beyond the square root with a short cofactor
-/

namespace EchoBand
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

def width (N : ℕ) := (N:ℝ)*log (log N)/log N^3
def shell (N : ℕ) := band (width N/16) (width N)

structure Ready (N : ℕ) : Prop where
  nat : 1 ≤ N
  log1 : 1 ≤ log N
  twice : 1 ≤ log (log N)
  wide : sqrt N ≤ width N/16
  short : width N ≤ N
  enough : width N / (4*log N) ≤ (shell N).card
  many : (N:ℝ)/(4*log N) ≤ EchoShape.volume N

variable {N p : ℕ}

theorem Ready.hl (h : Ready N) : 0 < log N := zero_lt_one.trans_le h.log1

theorem Ready.hp (h : Ready N) : 0 < width N := by
  have hx : 0 < sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.nat)
  linarith only [hx,h.wide]

theorem Ready.sq (h : Ready N) : (N:ℝ) ≤ width N ^ 2 := by
  have h₁ := h.wide.trans (div_le_self h.hp.le (by norm_num))
  exact (Real.sqrt_le_iff.mp h₁).2

theorem Ready.mem (h : Ready N) (hp : p ∈ shell N) :
    p.Prime ∧ sqrt N < p ∧ width N/16 < p ∧ (p:ℝ) ≤ width N := by
  obtain ⟨hv,hu,hr⟩ := (mem_band (by have := h.hp; positivity) h.hp.le).mp hp
  exact ⟨hr,h.wide.trans_lt hv,hv,hu⟩

theorem Ready.full (h : Ready N) : 0 < (shell N).card := by
  have hw := h.hp
  have hl := h.hl
  exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) h.enough)

theorem interval : ∀ᶠ N : ℕ in atTop, sqrt N ≤ width N / 16 ∧ width N ≤ N := by
  filter_upwards [ProfileSquares.asymptotics,RareCut.slow 3 16] with N h hh
  have hl := zero_lt_one.trans_le h.2.1
  have hn := h.1
  have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) h.2.2.1
  have he := (mul_le_mul_of_nonneg_right hh (sqrt_nonneg N)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))
  unfold width
  constructor
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [he,hm]
  rw [div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (Real.log_le_self hl.le).trans (le_self_pow₀ h.2.1 (by decide))

theorem population (hn : 1 ≤ N) (hl : 1 ≤ log N) (hw : sqrt N ≤ width N/16)
    (hu : width N ≤ N)
    (hp : width N/(2*log (width N)) ≤ (primes (width N)).card)
    (hb : ((primes (width N/16)).card:ℝ) ≤ 2*(width N/16)/log (width N/16)) :
    width N/(4*log N) ≤ (shell N).card := by
  have hs : 0 < sqrt N := by positivity
  have hz := hs.trans_le hw
  have hZ : width N/16 ≤ width N := by linarith only [hz]
  have hh := Real.log_le_log hs hw
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at hh
  have hd : 0 < log (width N/16) := by linarith only [hl,hh]
  have hg := Real.log_le_log hz hZ
  have hw' := hz.trans_le hZ
  have hv := Real.log_le_log hw' hu
  have h₀ : primes (width N) ⊆ shell N ∪ primes (width N/16) := by
    intro p hx
    by_cases he : p ∈ primes (width N/16)
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h₀).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  have h₁ := (div_le_iff₀ (by have := hd.trans_le hg; positivity : 0 < 2*log (width N))).mp hp
  have h₂ := (le_div_iff₀ hd).mp hb
  rw [div_le_iff₀ (by positivity)]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hv
    (Nat.cast_nonneg (α:=ℝ) (primes (width N)).card),
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (primes (width N/16)).card),
    mul_le_mul_of_nonneg_right hc (zero_le_one.trans hl)]

theorem ready : ∀ᶠ N : ℕ in atTop, Ready N := by
  have ht : Tendsto (fun N : ℕ => sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => width N/16) atTop atTop :=
    tendsto_atTop_mono' _ (interval.mono fun _ h => h.1) ht
  have hy : Tendsto width atTop atTop := by
    apply tendsto_atTop_mono' _ _ hx
    filter_upwards [interval] with N h
    have hh := h.1
    have hs := sqrt_nonneg (N:ℝ)
    linarith
  filter_upwards [interval,ProfileSquares.asymptotics,EchoShape.plentiful,
    hx.eventually pi_bounds,hy.eventually pi_bounds] with N h hn hp hh hu
  exact ⟨hn.1,hn.2.1,hn.2.2.1,h.1,h.2,
    population hn.1 hn.2.1 h.1 h.2 hu.1 hh.2,hp⟩

end
end EchoBand
