import GoldbachSquarePrice
import GoldbachSquareRows

/-!
# A divisor moment for complements with a small square part
-/

namespace TauPowers
open Filter Finset Real DivisorMoments PrimeFamilies SquareRows PrimePrefix ProfileDivisors
open scoped Classical
noncomputable section

def mass (s : ℝ) (x : ℕ) := exp (s * log (tau x))

theorem lower {n : ℕ} (hn : 0 < n) : 1 ≤ tau n :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (WindowIncidence.divisors hn)

theorem squarefree {n : ℕ} (hs : Squarefree n) : tau n ≤ 2 ^ n.primeFactors.card := by
  have h : n.divisors.card ≤ n.primeFactors.powerset.card := by
    apply card_le_card_of_injOn Nat.primeFactors
    · intro d hd
      exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hs.ne_zero)
    intro a ha b hb he
    have h₁ := hs.squarefree_of_dvd (Nat.mem_divisors.mp ha).1
    have h₂ := hs.squarefree_of_dvd (Nat.mem_divisors.mp hb).1
    exact (value_pf h₁).symm.trans ((congrArg value he).trans (value_pf h₂))
  rw [card_powerset] at h
  unfold tau
  exact_mod_cast h

theorem split {x d k : ℕ} {s : ℝ} (hs : 0 ≤ s) (hk : 2*s ≤ k)
    (hx : 0 < x) (hd : 1 ≤ d) (hdx : d^2 ∣ x) (hf : Squarefree (x/d^2)) :
    mass s x ≤ tau d ^ k * exp ((x/d^2).primeFactors.card * (s*log 2)) := by
  have hp := zero_lt_one.trans_le (lower hd)
  have ht : tau x ≤ tau d ^ 2 * 2 ^ (x/d^2).primeFactors.card := by
    have h := submult (d^2) (x/d^2)
    rw [Nat.mul_div_cancel' hdx] at h
    exact h.trans (mul_le_mul (by rw [sq,sq]; exact submult _ _)
      (squarefree hf) (tau_pos _) (sq_nonneg _))
  have hu := Real.log_le_log (zero_lt_one.trans_le (lower hx)) ht
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hu
  norm_num at hu
  rw [mass,← Real.log_le_log_iff (exp_pos _) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (exp_pos _).ne',Real.log_pow,Real.log_exp]
  linarith only [mul_le_mul_of_nonneg_left hu hs,
    mul_le_mul_of_nonneg_right hk (Real.log_nonneg (lower hd))]

def small (N T : ℕ) (S : Finset ℕ) := S.filter fun n => ¬ProfileSquares.bad T (N-n)

theorem choice {N : ℕ} (T : ℕ) (S : Finset ℕ) (h : ∀ n ∈ S, n < N) :
    ∃ g : ℕ → ℕ, ∀ n ∈ small N T S,
      g n ∈ Icc 1 T ∧ (g n)^2 ∣ N-n ∧ Squarefree ((N-n)/(g n)^2) := by
  have h₁ (n : ℕ) : ∃ d : ℕ, d^2 ∣ N-n ∧ (n < N → Squarefree ((N-n)/d^2)) := by
    obtain ⟨d,v,he,hs⟩ := exists_sq_mul_squarefree (N-n)
    refine ⟨d,⟨v,he.symm⟩,fun hn => ?_⟩
    have hp : 0 < d^2 := Nat.pos_of_dvd_of_pos ⟨v,he.symm⟩ (Nat.sub_pos_of_lt hn)
    rwa [← he,Nat.mul_div_cancel_left _ hp]
  choose g hg using h₁
  refine ⟨g,fun n hn => ?_⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hn
  obtain ⟨hd,hf⟩ := hg n
  have hp := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt (h _ ha))
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun he => by simp [he] at hp),
    le_of_not_gt fun hh => hb ⟨g n,hh,hd⟩⟩,hd,hf (h _ ha)⟩

theorem main {s : ℝ} {k : ℕ} (hs : 0 ≤ s) (hk : 2*s ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < log N → 1 ≤ level N →
      ∀ S : Finset ℕ, (∀ n ∈ S, n < N) → ∀ H : ℝ, 0 ≤ H →
      (∀ m ∈ FractionalCover.rows N, (m.totient:ℝ)*ReflectedCounts.size N m S ≤ H) →
      ∀ T : ℕ, T^2 ≤ short N →
      ∑ n ∈ small N T S, mass s (N-n) ≤
        K * H * exp (PrimeTilt.mean N (fun _ => s*log 2)) := by
  obtain ⟨K,hK,h⟩ := quotient_moment (s*log 2)
    (mul_nonneg hs (Real.log_nonneg (by norm_num)))
  obtain ⟨M,hM,hm⟩ := SquarePrice.uniform k
  refine ⟨M*K,by positivity,fun N hl hx S hS H hH hrow T ht => ?_⟩
  obtain ⟨g,hg⟩ := choice T S hS
  let Z := K * H * exp (PrimeTilt.mean N (fun _ => s*log 2))
  rw [← sum_fiberwise_of_maps_to (g:=g) (fun n hn => (hg n hn).1)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hm (Icc 1 T))
    (show 0 ≤ Z by unfold Z; positivity)).trans_eq (by unfold Z; ring))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  let R := (small N T S).filter fun n => g n = d
  have hr (n : ℕ) (hn : n ∈ R) : n ∈ S ∧ d^2 ∣ N-n ∧ Squarefree ((N-n)/d^2) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp ha).1,hb ▸ (hg n ha).2⟩
  have hu := h N hl hx S H hH hrow (d^2) (one_le_pow₀ h₁)
    ((Nat.pow_le_pow_left h₂ _).trans ht) R (fun _ hn => (hr _ hn).1)
    (fun n hn => ⟨hS _ (hr _ hn).1,(hr n hn).2.1⟩)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (pow_nonneg (tau_pos d) k)).trans_eq
    (by unfold SquarePrice.weight Z; ring))
  rw [mul_sum]
  exact sum_le_sum fun n hn => split hs hk (Nat.sub_pos_of_lt (hS _ (hr n hn).1))
    h₁ (hr n hn).2.1 (hr n hn).2.2

end
end TauPowers
