import GoldbachShiftAxis

/-!
# Convert a power saving in each line to polynomially many neighbours per surviving cell
-/

namespace ShiftDecay
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis FanBudget FanScale TileSize ShiftGeometry

def order (c : ℝ) (N : ℕ) := ⌊(N:ℝ)^(c/4)⌋₊
def dust (N : ℕ) := (N:ℝ) / log N ^ 9

theorem small {c : ℝ} (hc : 0 < c) (C B : ℝ) :
    ∀ᶠ N : ℕ in atTop, 8*B*((log N)^(C+2))^2 * (log N)^9 ≤ (N:ℝ)^(c/4) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((C+2)*↑(2:ℕ)+↑(9:ℕ))
    (by positivity : (0:ℝ)<c/4)).tendsto_div_nhds_zero
  have hu := (tendsto_const_nhds (x:=8*B)).mul hh
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (hu.eventually (gt_mem_nhds (by simp : 8*B*0 < 1))),ProfileSquares.asymptotics] with N h hn
  have hl := zero_lt_one.trans_le hn.2.1
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  change 8*B*((log N)^((C+2)*↑(2:ℕ)+↑(9:ℕ)) / (N:ℝ)^(c/4)) < 1 at h
  rw [rpow_add_natCast hl.ne',rpow_mul_natCast hl.le,← mul_div_assoc,div_lt_one
    (by positivity),← mul_assoc] at h
  exact h.le

theorem width {C : ℝ} (hc : 0 ≤ C) {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N) :
    sqrt N ≤ bound C N ∧ (bound C N:ℝ) ≤ 2*(sqrt N*(log N)^(C+2)) := by
  have ht := (cut (by positivity : 0 ≤ C+2) hl).2
  have hh := (basic (a:=C+2) hl).2
  have hv : 1 ≤ sqrt N := one_le_sqrt.mpr (by exact_mod_cast hn)
  have hw := Nat.floor_le ((sqrt_nonneg _).trans ht)
  rw [bound,Nat.cast_add,Nat.cast_one]
  exact ⟨ht.trans (Nat.lt_floor_add_one _).le, by linarith only [ht,hh,hv,hw]⟩

theorem budget {C c B : ℝ} (hc : 0 ≤ C) (h : 0 < c) (hb : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, 2*(bound C N:ℝ) * (order c N * (B*(bound C N:ℝ)^(1-c))) ≤ dust N := by
  filter_upwards [small h C B,ProfileSquares.asymptotics] with N hs hn
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  have hl := zero_lt_one.trans_le hn.2.1
  let z : ℝ := bound C N
  let t := (N:ℝ)^(c/4)
  let a := (log N)^(C+2)
  obtain ⟨hy,hw⟩ := width hc hn.1 hn.2.1
  have hz : 0 < z := (sqrt_pos.mpr hN).trans_le hy
  have ht : 0 < t := by unfold t;positivity
  have hh : t*t ≤ z^c := by
    refine le_trans ?_ (rpow_le_rpow (sqrt_nonneg _) hy h.le)
    rw [sqrt_eq_rpow,← rpow_mul hN.le,show (1:ℝ)/2*c=c/4+c/4 by ring,rpow_add hN]
  have hw' : z^2 ≤ 4*N*a^2 := by
    apply (pow_le_pow_left₀ hz.le hw 2).trans_eq
    rw [mul_pow,mul_pow,sq_sqrt hN.le]
    unfold a
    ring
  have hk : (order c N:ℝ) ≤ t := Nat.floor_le ht.le
  change 2*z*((order c N:ℝ)*(B*z^(1-c))) ≤ (N:ℝ)/log N^9
  rw [rpow_sub hz,rpow_one]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < z^c)
  calc
    _ = 2*z^2*(order c N:ℝ)*B := by
      field_simp
    _ ≤ 2*(4*N*a^2)*t*B := by gcongr
    _ ≤ (N:ℝ)/log N^9*(t*t) := by
      change 8*B*a^2*log N^9 ≤ t at hs
      field_simp
      nlinarith only [hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem saving {C : ℝ} (hc : 0 ≤ C) (input : Power) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ U ⊆ catalog C N,
      ((U \ inner U (order c N)).card:ℝ) ≤ dust N := by
  obtain ⟨c,B,hc',h⟩ := input
  let B' := max B 0
  refine ⟨c,hc',?_⟩
  filter_upwards [budget hc hc' (le_max_right B 0)] with N hh
  intro U hu
  refine (ShiftAxis.loss (c:=c) (B:=B') hu rfl ?_ _).trans hh
  intro S hs hf
  exact (h _ (Nat.succ_pos _) S hs hf).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end
end ShiftDecay
