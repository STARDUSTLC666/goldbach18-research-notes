import GoldbachOrbitTwist

/-!
# Prime auxiliary moduli between N/(2t) and N/t, with no factorization assumption on N
-/

namespace OrbitBand
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitPhase OrbitSieve OrbitTwist OrbitOdd MaskCapacity

def band (N : ℕ) (t : ℝ) (q : ℕ) : Prop :=
  q.Prime ∧ sqrt N < q ∧ (q:ℝ) ≤ N ∧ (N:ℝ) ≤ 2*q*t ∧ (q:ℝ)*t ≤ N

theorem find :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1 ≤ t → t ≤ log N → ∃ q : ℕ, band N t q := by
  filter_upwards [ProfileSquares.asymptotics,RareCut.slow 1 2] with N hn hu
  intro t ht ht'
  rw [pow_one] at hu
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  have hs : 1 ≤ sqrt N := Real.one_le_sqrt.mpr hx
  have hl : sqrt N ≤ (N:ℝ)/(2*t) := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [ht',hu] : 2*t ≤ sqrt N)
      (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
  have he : 1 ≤ ⌊(N:ℝ)/(2*t)⌋₊ := Nat.le_floor (by simpa using hs.trans hl)
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.ne_of_gt he)
  have ha := Nat.lt_of_floor_lt h₁
  have hb : (q:ℝ) ≤ 2 * (⌊(N:ℝ)/(2*t)⌋₊:ℝ) := by exact_mod_cast h₂
  have hc := hb.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have hd : (q:ℝ)*t ≤ N := by
    rw [← le_div_iff₀ hp]
    exact hc.trans_eq (by field_simp)
  refine ⟨q,hq,hl.trans_lt ha,(le_mul_of_one_le_right (Nat.cast_nonneg _) ht).trans hd,?_,hd⟩
  linarith only [(div_lt_iff₀ (by positivity : 0 < 2*t)).mp ha]

theorem high {N q : ℕ} [NeZero q] {t : ℝ} (hb : band N t q)
    {χ : DirichletCharacter ℂ q} (h : χ ∈ oddSet q) : sqrt N < χ.conductor := by
  rw [primitive hb.1 h]
  exact hb.2.1

theorem coarse {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (∃ q : ℕ, band N (log N) q) ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log N) q → ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) →
      |mixed N q w D A| ≤ (error C + kappa C) * (N:ℝ) * base N := by
  filter_upwards [find,OrbitTwist.upper hc,ProfileSquares.asymptotics] with N hf h hn
  refine ⟨hf _ hn.2.1 le_rfl,?_⟩
  intro D A hs ht q hz hb w hw
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le q)
  exact h D A hs ht q hz hb.2.2.1 ((mul_le_mul_of_nonneg_right hp
    (Real.log_natCast_nonneg _)).trans hb.2.2.2.2) w hw

theorem fine :
    ∀ᶠ N : ℕ in atTop, ∃ q : ℕ, band N (log (log N)) q := by
  filter_upwards [find,ProfileSquares.asymptotics] with N h hn
  exact h _ hn.2.2.1 ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hn.2.1)).trans
    (by linarith))

theorem lower {N q : ℕ} (hb : band N (log (log N)) q) (hl : 1 ≤ log (log N)) :
    (N:ℝ) ≤ 4 * q.totient * log (log N) := by
  have hq : (2:ℝ) ≤ q := by exact_mod_cast hb.1.two_le
  rw [Nat.totient_prime hb.1,Nat.cast_sub hb.1.pos,Nat.cast_one]
  linarith only [hb.2.2.2.1,mul_le_mul_of_nonneg_right hq (zero_le_one.trans hl)]

end
end OrbitBand
