import GoldbachFreeInverse

/-!
# A target-scale bound from the cost of the occupied rows
-/

namespace FreeThreshold
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeCoverage FreeInverse FreeMain EulerBounds MaskCapacity ClassParameters
  PairedAsymptotic PrimeFamilies FactorLoss
open MarkedUniform (levelZ)

def above (N : ℕ) (S : Finset ℕ) := S.filter fun n => levelZ N < n

def economical (J : ℝ) (N : ℕ) (S : Finset ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ level N ^ 3 ∧
    total N m (above N S) ≤ J * log (log N) * m.totient

def constant (C J : ℝ) := coeff C * J + 441

theorem constant_pos {C J : ℝ} (hc : 0 ≤ C) (hj : 0 ≤ J) : 0 < constant C J :=
  by
    unfold constant
    linarith only [mul_nonneg (coeff_pos hc).le hj]

theorem totient_uniform :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ N →
    (m:ℝ) ≤ 40 * log (log N) * m.totient := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileSquares.asymptotics,ht.eventually logsum_le] with N h hw
  intro m hm hmn
  change W (PrimeBand.primes (log N)) ≤ 3 * log (log N) at hw
  have hL := zero_lt_one.trans_le h.2.1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have h₁ := (div_le_one hL).mpr (Real.log_le_log hm' (Nat.cast_le.mpr hmn))
  have h₂ : P m ≤ 40 * log (log N) := by
    unfold P
    linarith only [LogWindow.euler (good.factors m),split_bound hm hL,hw,h₁,h.2.2.1]
  have h₃ := ClassParameters.totient hm
  rw [← one_div,div_eq_div_iff hm'.ne' hp.ne',one_mul] at h₃
  exact h₃.symm.trans_le (mul_le_mul_of_nonneg_right h₂ hp.le)

theorem small_part {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hz : 1 ≤ levelZ N) (hz' : levelZ N ^ 2 ≤ level N) (hx : (log N)^5 ≤ level N) :
    (levelZ N:ℝ) ≤ scale N := by
  have hz₁ : (levelZ N:ℝ) ≤ level N :=
    Nat.cast_le.mpr ((le_self_pow₀ hz (by decide : 2 ≠ 0)).trans hz')
  have h₁ : (1:ℝ) ≤ level N := (show (1:ℝ) ≤ levelZ N by exact_mod_cast hz).trans hz₁
  have h₂ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have := zero_lt_one.trans_le hl
  refine le_trans ?_ (ClassInterval.unit_le hl hll)
  rw [unitError,le_div_iff₀ (by positivity)]
  exact (mul_le_mul hz₁ hx (by positivity) (by positivity)).trans
    (by
      rw [← sq]
      exact (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 8)).trans
        ((level_power hn).trans (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ h₂ (by decide)⟩)))

theorem discard {N : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, n.Prime) :
    (S.card:ℝ) ≤ (above N S).card + (levelZ N:ℝ) := by
  have hu : S ⊆ above N S ∪ Icc 1 (levelZ N) := by
    intro n hn
    rcases lt_or_ge (levelZ N) n with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨(hs _ hn).pos,h⟩)
  have h₁ := (card_le_card hu).trans (card_union_le _ _)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h₁
  exact_mod_cast h₁

theorem avoids {N : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, n.Prime) :
    rough (levelZ N) (above N S) := by
  intro n hn p hp h
  obtain ⟨hn,hh⟩ := mem_filter.mp hn
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  exact (hl.trans_lt hh).ne (((hs n hn).eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)

theorem tail {N : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    40 * log (log N) * loss N ≤ 440 * scale N := by
  have := zero_lt_one.trans_le hl
  have := zero_lt_one.trans_le hll
  have hh := one_le_mul_of_one_le_of_one_le hll hl
  unfold loss scale
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)]

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ J : ℝ, economical J N S → (S.card:ℝ) ≤ constant C J * scale N := by
  filter_upwards [FreeInverse.global hc,totient_uniform,ClassParameters.levels,
    ProfileSquares.asymptotics] with N hs hφ hv h
  intro D A hd ht S hS J hj
  obtain ⟨m,hm,hm',hc'⟩ := hj
  have hl := h.2.1
  have hll := h.2.2.1
  have h₁ : ∀ n ∈ S, n.Prime := fun n hn => (hd.1 n (hS hn)).1
  have h₂ := hs m hm hm' D A hd ht _ (Or.inl ((filter_subset _ _).trans hS)) (avoids h₁)
  have h₃ : m ≤ N := (Nat.le_mul_of_pos_left _ (one_le_pow₀ hv.1)).trans
    (FreeTail.small h.1 hv.1 hv.2.1 hm')
  have h₄ : 0 ≤ loss N := by
    have := zero_le_one.trans hl
    unfold loss
    positivity
  have hφ' : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have h₅ : ((above N S).card:ℝ) ≤ coeff C * J * scale N + 440 * scale N := by
    apply le_of_mul_le_mul_left _ hφ'
    refine h₂.trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left hc'
        (mul_nonneg (coeff_pos hc).le (base_nonneg hl))).trans_eq ?_
      rw [← base_scale]
      ring
    · refine (mul_le_mul_of_nonneg_right (hφ m hm h₃) h₄).trans ?_
      rw [mul_right_comm, mul_comm _ (m.totient:ℝ)]
      exact mul_le_mul_of_nonneg_left (tail hl hll) hφ'.le
  unfold constant
  linarith only [discard (N:=N) h₁,h₅,small_part h.1 hl hll hv.1 hv.2.1 hv.2.2.1]

end
end FreeThreshold
