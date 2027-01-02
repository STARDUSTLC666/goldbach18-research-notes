import GoldbachAnchorScale

/-!
# Uniform margins between the prime bands
-/

namespace AnchorWidths
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open MarkedUniform AnchorScale FanScale PrimeBand

def width (a : ℝ) (N : ℕ) := 4096 * (log N)^(a+1)
def reach (a : ℝ) (N : ℕ) := 32 * (log N)^(a+1)

variable {a C : ℝ} {N p r q : ℕ}

theorem low_width (hc : 0 ≤ C) (h : Ready C N) (ha : a ≤ C+2) :
    width a N ≤ levelZ N := by
  have hl := (h.logs hc).1
  have hℓ := zero_lt_one.trans_le hl
  have ht := (Real.rpow_le_rpow_of_exponent_le hl (by linarith : a+1+2 ≤ C+5)).trans h.logbound
  rw [Real.rpow_add hℓ,show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast] at ht
  rw [width,mul_comm]
  exact (mul_le_mul_of_nonneg_left (by nlinarith only [h.big] : 4096 ≤ log N ^ 2)
    (by positivity : 0 ≤ log N^(a+1))).trans ht

theorem nested (h : 4096 ≤ log N) : width (C+1) N ≤ reach (C+2) N := by
  have hp : 0 < log N := by linarith
  have he : (log N)^(C+2+1) = (log N)^(C+1+1)*log N := by
    rw [show C+2+1 = C+1+1+1 by ring,Real.rpow_add_one hp.ne']
  rw [width,reach,he,mul_left_comm 32,
    mul_comm 4096]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem scale (hc : 0 ≤ C) (h : Ready C N) (ha : a ≤ C+2) :
    (levelZ N:ℝ)^15 ≤ CensusScale.countScale a N := by
  have hl := (h.logs hc).1
  have hp := zero_lt_one.trans_le hl
  have ht := (Real.rpow_le_rpow_of_exponent_le hl (by linarith : a+2 ≤ C+5)).trans h.logbound
  rw [CensusScale.countScale,(basic hl).1,le_div_iff₀ hp,le_div_iff₀ (by positivity),mul_assoc,
    mul_comm (log N),← Real.rpow_add_one hp.ne',show a+1+1 = a+2 by ring]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (levelZ N:ℝ)^15)).trans
    (by rw [← pow_succ];exact (h.root hc).1)

theorem band (hc : 0 ≤ C) (h : Ready C N) (ha : a ≤ C+2) (hw : CensusWindow.Ready a N)
    (hr : r ∈ CensusWindow.dense a N) :
    (levelZ N:ℝ) < r ∧ (∀ p : ℕ, (p:ℝ) ≤ reach a N → ((r*p:ℕ):ℝ) ≤ sqrt N) ∧
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ sqrt N → r ∣ q → ∀ p : ℕ, p.Prime → p ∣ q →
      p = r ∨ (p:ℝ) ≤ width a N := by
  have hl := hw.log1
  have hp := zero_lt_one.trans_le hl
  have hz : (1:ℝ) < levelZ N := by linarith only [(h.logs hc).2.2]
  obtain ⟨h₁,h₂,hpr⟩ := (mem_band hw.pos.le (hw.pos.trans_le hw.compare).le).mp hr
  have h₃ : sqrt N < (r:ℝ) * width a N := by
    rw [CensusWindow.left,(basic hl).1,div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)] at h₁
    unfold width
    linarith only [h₁]
  have hh : (levelZ N:ℝ) < r := by
    by_contra! he
    have ha' := mul_le_mul he (low_width hc h ha) (by unfold width;positivity)
      (Nat.cast_nonneg _)
    rw [← sq] at ha'
    exact h₃.not_ge (ha'.trans ((pow_le_pow_right₀ hz.le (by decide : (2:ℕ) ≤ 16)).trans
      (h.root hc).1))
  refine ⟨hh,?_,?_⟩
  · intro p hv
    rw [Nat.cast_mul]
    rw [CensusWindow.right,(basic hl).1,le_div_iff₀ (by norm_num),
      le_div_iff₀ (by positivity)] at h₂
    refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans ?_
    unfold reach
    linarith only [h₂]
  intro q hq hb hd p hp hpd
  rcases eq_or_ne p r with he|he
  · exact Or.inl he
  have ht := ((Nat.coprime_primes hpr hp).mpr he.symm).mul_dvd_of_dvd_of_dvd hd hpd
  have hv : (r:ℝ)*p ≤ sqrt N := (by exact_mod_cast Nat.le_of_dvd hq ht :
    (r:ℝ)*p ≤ q).trans hb
  exact Or.inr (le_of_mul_le_mul_left (hv.trans h₃.le) (Nat.cast_pos.mpr hpr.pos))

end
end AnchorWidths
