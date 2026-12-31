import GoldbachPeriodMax

/-!
# A truncated indicator of avoiding a set of small prime divisors

The pointwise error is independent of the chosen set of primes. The square
of the error is summable with room for the maximal estimate.
-/

namespace LocalSieve
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging
open scoped Classical
noncomputable section

def tiny (N : ℕ) (J : Finset ℕ) := J ⊆ (small N).primesLE
def rough (N : ℕ) (J : Finset ℕ) (n : ℕ) := ∀ p ∈ J, ¬p ∣ N-n
def tail (N n : ℕ) := if (log N)^22 < tau (N-n) then tau (N-n) else 0

theorem primes {N : ℕ} {J : Finset ℕ} (h : tiny N J) : good J :=
  fun _ hp => (Nat.mem_primesLE.mp (h hp)).2

theorem short :
    ∀ᶠ N : ℕ in atTop, ∀ J : Finset ℕ, tiny N J → ∀ x : ℕ, 0 < x →
    tau x ≤ (log N)^22 → ∀ d : ℕ, d ∣ value J → d ∣ x → d ≤ level N := by
  filter_upwards [ProfileSquares.asymptotics] with N h
  intro J hJ x hx ht d hd hdx
  have hg := primes hJ
  have hs := hg.sq.squarefree_of_dvd hd
  have he := Nat.primeFactors_mono hdx hx.ne'
  have hh := h.2.2.1
  have hl := zero_lt_one.trans_le h.2.1
  have hw := Real.log_le_log (lt_of_lt_of_le (by positivity) (WindowIncidence.divisors hx)) ht
  rw [Real.log_pow] at hw
  norm_num at hw
  have hv := WindowIncidence.log_count hx
  unfold WindowIncidence.number at hv
  have hc : (d.primeFactors.card:ℝ) ≤ 33 * Real.log (Real.log N) := by
    linarith only [hw,hv,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he)]
  have hsub := Nat.primeFactors_mono hd hg.pos.ne'
  rw [hg.pf] at hsub
  have hdp : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  apply Nat.le_floor
  apply (Real.log_le_log_iff hdp (Real.exp_pos _)).mp
  have hval := TruncatedProducts.log_value (good.factors d)
  rw [value_pf hs] at hval
  rw [Real.log_exp,hval]
  have hb (p : ℕ) (hp : p ∈ d.primeFactors) :
      Real.log p ≤ Real.log N / (576 * Real.log (Real.log N)) := by
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (hJ (hsub hp))
    exact (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
      ((Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.exp_pos _).le))).trans_eq
        (Real.log_exp _)
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  have hp := zero_lt_one.trans_le hh
  field_simp
  linarith

theorem tail_nonneg (N n : ℕ) : 0 ≤ tail N n := by
  unfold tail
  split
  · exact tau_pos _
  exact le_rfl

theorem moment {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N) :
    ∑ n ∈ range N, tail N n ^ 2 ≤ 2^31 * (N:ℝ) / (log N)^35 := by
  have hp := zero_lt_one.trans_le hl
  have hb (n : ℕ) (_ : n ∈ range N) : tail N n ^ 2 ≤ tau (N-n)^5 / (log N)^66 := by
    have ht := tau_pos (N-n)
    rw [tail]
    split
    next h =>
      rw [le_div_iff₀ (by positivity),show 66 = 22*3 by decide,pow_mul]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le 3)
        (sq_nonneg _)).trans_eq (by ring)
    rw [sq,zero_mul]
    positivity
  have hu : (∑ n ∈ range N, tau (N-n)^5) ≤ ∑ x ∈ Icc 1 N, tau x^5 := by
    refine sum_le_sum_of_injOn (fun n => N-n) ?_ (image_subset_iff.mpr ?_)
      (fun _ _ => le_rfl) (fun i _ _ => pow_nonneg (tau_pos i) _)
    · intro a ha b hb' he
      have ha' := mem_range.mp ha
      have hb'' := mem_range.mp hb'
      change N-a = N-b at he
      omega
    exact fun a ha => mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_range.mp ha),Nat.sub_le N a⟩
  have h := hu.trans (moment_bound 5 N hn)
  have h' : (∑ n ∈ range N, tau (N-n)^5) ≤ N * (2*log N)^31 :=
    h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : 1+log N ≤ 2*log N) 31) (by positivity))
  refine (sum_le_sum hb).trans ?_
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right h' (by positivity : 0 ≤ (log N)^66)).trans_eq ?_
  field_simp

end
end LocalSieve
