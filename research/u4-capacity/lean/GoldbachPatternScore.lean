import GoldbachPatternEvent

/-!
# Scores of complete labels

Project nonunit residues to 1 modulo q. The projection keeps the set of
divisors unchanged and is the identity on the retained part. Thus empirical
probabilities are normalized even for subsets meeting the exceptional set.
-/

namespace PatternScore
open Filter Finset Real PatternTransfer PatternLaw PatternAtoms ClassCapacity CleanRows
  ProfileDivisors ProfileTransfer SwapAveraging CharacterTransfer PairedAsymptotic MaskCapacity PatternEvent
  PrimeFamilies MaskAverage EulerBounds
open scoped Classical
noncomputable section

def point (N q : ℕ) (W : Finset ℕ) (n : ℕ) : Label :=
  (if q.Coprime (n % q) then n % q else 1 % q, hits N W n)

def test (q : ℕ) (W : Finset ℕ) (w : Label → ℝ) : Prop :=
  (∀ v ∈ space q W, 0 ≤ w v) ∧ ∑ v ∈ space q W, atom q W v * w v ≤ 1

theorem valid (N : ℕ) {q : ℕ} (hq : 1 ≤ q) (W : Finset ℕ) (n : ℕ) :
    point N q W n ∈ space q W := by
  refine mem_product.mpr ⟨mem_filter.mpr ?_,mem_powerset.mpr (filter_subset _ _)⟩
  simp only [point]
  split
  · exact ⟨mem_range.mpr (Nat.mod_lt _ hq),by assumption⟩
  refine ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩
  change q.gcd (1 % q) = 1
  rw [Nat.gcd_comm,← Nat.gcd_rec]
  exact Nat.coprime_one_right _

theorem unchanged {N q n : ℕ} {W : Finset ℕ} (h : sample N q W n ∈ space q W) :
    point N q W n = sample N q W n := by
  have h' : q.Coprime (n % q) := (mem_filter.mp (mem_product.mp h).1).2
  simp [point,sample,h']

theorem average {C : ℝ} {N q : ℕ} {W R : Finset ℕ} {w : Label → ℝ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hr : regular C N q R) (hw : legal N q W)
    (ht : test q W w) :
    ∑ n ∈ R, w (point N q W n) ≤ budget C N := by
  have hs := (hr W hw).1
  rw [sum_congr rfl (fun n hn => congrArg w (unchanged (hs n hn))),
    ← sum_fiberwise_of_maps_to hs]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht.2 (PatternEvent.nonneg hc hl)).trans_eq (mul_one _))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [sum_congr rfl (fun n hn => congrArg w (mem_filter.mp hn).2),
    sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hr W hw).2 v hv) (ht.1 v hv)

theorem floor_mass :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ q : ℕ, 1 ≤ q → q ≤ level N →
    ∀ W : Finset ℕ, legal N q W → ∀ n < N, 1 ≤ 64 * (N:ℝ)^3 * atom q W (point N q W n) := by
  filter_upwards [PatternCost.estimate (C:=0) le_rfl,ClassParameters.range_bound (C:=0) le_rfl,
    ProfileSquares.asymptotics] with N h hr hn
  intro he q hq hQ W hw n hlt
  let H := hits N W n
  have hH : H ⊆ W := filter_subset _ _
  have hg := (good_of hw).sub hH
  have hp := unit_pos hg.pos
  have hq' := unit_pos hq
  have hv : ((value H).totient:ℝ) ≤ N := by
    exact_mod_cast ((Nat.totient_le _).trans (Nat.le_of_dvd
      (Nat.sub_pos_of_lt hlt) (PatternLaw.prod_dvd hlt (good_of hw)))).trans (Nat.sub_le _ _)
  have hu : (q.totient:ℝ) ≤ N :=
    ((Nat.cast_le.mpr ((Nat.totient_le q).trans hQ)).trans hr.2.1).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast hn.1) (by decide)⟩)
  have hm : 1 ≤ 64 * log N * miss (W \ H) := by
    refine le_trans ?_ (h he q hq W hw H hH)
    exact E_ge fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hh := miss_pos (J:=W \ H) (fun p h' => three he hw p (Finset.mem_sdiff.mp h').1)
  have ht : 1 ≤ 64 * (N:ℝ) * miss (W \ H) := by
    have h₀ : log N ≤ (N:ℝ) := by linarith [log_le_sub_one_of_pos (Nat.cast_pos.mpr hn.1)]
    exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by norm_num)) hh.le)
  change 1 ≤ 64 * (N:ℝ)^3 * (hit H * miss (W \ H) / q.totient)
  rw [hit_eq hg]
  field_simp
  have h₁ := mul_le_mul hv hu hq'.le (Nat.cast_nonneg _)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left ht (sq_nonneg (N:ℝ))]

end
end PatternScore
