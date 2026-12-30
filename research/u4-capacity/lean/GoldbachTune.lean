import GoldbachCover
import GoldbachLayers
import GoldbachMarked

/-!
# Tune the degree to the size of a prescribed prime list
-/

namespace TagLift
open Filter Finset Real RoundApply RoundTests TwistMask TwistBoost TwistLevels TwistStats
  SwapAveraging PairedBound PairedAsymptotic CharacterTransfer SemiprimeReduction ResidueSwap
  ShortStock MaskCapacity
open scoped Classical
noncomputable section

theorem tune {N : ℕ} {m : ℝ} (hm : m ≤ ell N^2) (r : ℕ)
    (hr : ell N^2 ≤ 4*4^r) :
    ∃ t : ℕ, t ≤ r ∧ m ≤ 8192*4^t ∧ (t = 0 ∨ 2048*4^t ≤ m) := by
  by_cases h : m < 2048
  · exact ⟨0,Nat.zero_le _,by norm_num; linarith,Or.inl rfl⟩
  obtain ⟨t,ht,h'⟩ := exists_nat_pow_near (show 1 ≤ m/2048 by linarith)
    (by norm_num : (1:ℝ)<4)
  rw [pow_succ] at h'
  refine ⟨t,?_,by linarith,Or.inr (by linarith)⟩
  by_contra! hn
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn.le
  linarith [show (0:ℝ) < 4^t by positivity]

theorem adaptive {N : ℕ} {P A : Finset ℕ} {Q E : ℝ} {t : ℕ}
    (hp : 0 < P.card) (hc : t=0 ∨ 2048*(4:ℝ)^t ≤ P.card)
    (hL : 64 ≤ L N) (hl : 2048*(4:ℝ)^t ≤ L N)
    (hn : (32*L N)^2 ≤ Q) (hP : band N (L N) P)
    (hf : flat Q E A) (he : E ≤ (A.card:ℝ)/L N^2) :
    (4:ℝ)^t*A.card/(128*L N) ≤ mass A (fun n => boost t (avg N P n)) := by
  rcases hc with rfl|hu
  · have hv := NarrowTest.mean hp hL hn hP hf he
    rw [pow_zero,one_mul]
    change _ ≤ ∑ a ∈ A, avg N P a
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)).trans hv
  exact NarrowTest.lower hu hl hn hP hf he

theorem baseline (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, 6*8589934592*err N (c+10) ≤ base N := by
  filter_upwards [power (c+13) (6*8589934592),grow.eventually (eventually_ge_atTop 1),
    grow₂.eventually (eventually_ge_atTop 1)] with N h hl he
  have hp : 0 < L N := by linarith
  have hs : (root N)^2 = (N:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  change 6*8589934592*(root N*L N^(c+10)) ≤ (N:ℝ)*ell N/L N^3
  rw [le_div_iff₀ (by positivity)]
  rw [show c+13=c+10+3 by omega,pow_add] at h
  linarith only [mul_le_mul_of_nonneg_left h hr,hs,
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) he]

theorem mass_bound {N t : ℕ} {m a : ℝ} (hl : 0 < L N) (he : 0 ≤ ell N)
    (hm : m ≤ 8192*4^t) (ha : ell N/8192*N ≤ a*L N^2) :
    m*base N ≤ 8589934592 * (4^t*a/(128*L N)) := by
  change m*((N:ℝ)*ell N/L N^3) ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (N:ℝ)*ell N by positivity),
    mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 4^t)]

theorem hit_list {N n : ℕ} {P : Finset ℕ} (hh : n < N) (t : ℕ)
    (h : boost t (avg N P n) ≠ 0) : ∃ p ∈ P, p ∣ N-n := by
  by_contra hn
  apply h
  have hz (p : ℕ) (hp : p ∈ P) : hit N p n = 0 := by
    unfold hit
    simp only [ZMod.natCast_eq_natCast_iff]
    exact ite_eq_right fun hd => hn ⟨p,hp,(Nat.modEq_iff_dvd' hh.le).mp hd.symm⟩
  rw [avg,sum_eq_zero hz,zero_div,TwistBoost.zero]

end
end TagLift
