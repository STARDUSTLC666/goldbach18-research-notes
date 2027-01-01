import GoldbachFanReduction

/-!
# The comparison pool attains the leading row estimate up to a lower-order term
-/

namespace FanStock
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanRows FanPrime FanPool

def stock (a : ℝ) (N : ℕ) :=
  choices a N (fun p => band (sqrt N) ((N:ℝ)/p))

variable {N : ℕ} {a : ℝ}

theorem pair (hl : 1 ≤ log N) (hn : 0 < N) {e : (_ : ℕ) × ℕ} (he : e ∈ stock a N) :
    TileBlock.proper (e.1,e.2) ∧ product e ∈ pool a N := by
  obtain ⟨hp,hq⟩ := mem_sigma.mp he
  have hd := zero_lt_one.trans_le hl
  have hy : 0 < low a N := by rw [(basic hl).1];positivity
  obtain ⟨h₀,hu,hp⟩ := (mem_band hy.le (sqrt_nonneg _)).mp hp
  obtain ⟨hv,hx,hq⟩ := (mem_band (sqrt_nonneg (N:ℝ)) (by positivity)).mp hq
  have ht : e.1 ≤ e.2 := Nat.cast_le.mp (hu.trans hv.le)
  have hb : (e.2:ℝ) * e.1 ≤ N := (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mp hx
  have hN : e.1*e.2 ≤ N := by rw [mul_comm];exact_mod_cast hb
  have h₂ : 2 ≤ e.1*e.2 := hp.two_le.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have hv' : low a N * high a N = N := by
    rw [(basic hl).1,(basic hl).2]
    field_simp
    exact sq_sqrt (Nat.cast_nonneg _)
  have hz : (e.2:ℝ) < high a N := by
    have h := mul_lt_mul_of_pos_right h₀ (Nat.cast_pos (α:=ℝ) |>.mpr hq.pos)
    exact lt_of_mul_lt_mul_left (by linarith only [h,hb,hv']) hy.le
  exact ⟨⟨hp,hq,ht⟩,mem_core.mpr ⟨mem_Icc.mpr ⟨h₂,hN⟩,e.1,e.2,hp,hq,ht,rfl,h₀,hz⟩⟩

theorem injection (hl : 1 ≤ log N) (hn : 0 < N) :
    (stock a N).card ≤ (pool a N).card := by
  apply card_le_card_of_injOn product (fun _ he => (pair hl hn he).2)
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
  have ht : (x,y) = (u,v) := TileBlock.unique (pair hl hn hx).1 (pair hl hn hu).1 he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  rfl

theorem loss (hl : 1 ≤ log N) (hn : 0 < N) :
    allowance a N ≤ (pool a N).card + ((primes (sqrt N)).card:ℝ)^2 := by
  have h := sum_le_sum (s:=window a N) fun p _ =>
    (card_le_card_sdiff_add_card (s:=primes ((N:ℝ)/p)) (t:=primes (sqrt N)))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have ht : (window a N).card ≤ (primes (sqrt N)).card := card_le_card sdiff_subset
  have hi := injection (a:=a) hl hn
  rw [stock,choices,card_sigma] at hi
  have he := h.trans (Nat.add_le_add hi (Nat.mul_le_mul_right _ ht))
  rw [allowance,← Nat.cast_sum,sq]
  exact_mod_cast he

theorem lower {a b : ℝ} (ha : 0 ≤ a) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, 4*a/b^2*V N - 32*J N ≤ ((pool a N).card:ℝ) := by
  filter_upwards [ProfileSquares.asymptotics,root.eventually pi_bounds,total ha hb]
    with N hn hp h
  have hl := hn.2.1
  have hs : ((primes (sqrt N)).card:ℝ)^2 ≤ 16*J N := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hp.2 2).trans_eq ?_
    rw [log_sqrt (Nat.cast_nonneg _),J]
    field_simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  linarith only [hs,h.1,loss (a:=a) hl hn.1]

end
end FanStock
