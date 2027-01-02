import GoldbachBeaconCells

/-!
# Transfer of the small sieve using only the target classes
-/

namespace BeaconTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanFactor BeaconCells SieveDiagonal SquareSieve

variable {C H : ℝ} {N z d e : ℕ} {D A : Finset ℕ}

theorem divides (hs : Squarefree d) (h : d ≤ z) : d ∣ value z.primesLE := by
  have he : d.primeFactors ∈ family z := mem_family.mpr ⟨good.factors d,(value_pf hs).trans_le h⟩
  rw [← value_pf hs]
  exact value_dvd (mem_powerset.mp (mem_filter.mp he).1)

theorem product (w : Coeff z) (d e : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, w.atom N d n * w.atom N e n) =
    ((congruent N (d.lcm e) S).card:ℝ) * (w.coeff d * w.coeff e) := by
  have h (n : ℕ) : w.atom N d n * w.atom N e n =
      if n*n ≡ n*N [MOD d.lcm e] then w.coeff d * w.coeff e else 0 := by
    simp only [← Nat.modEq_and_modEq_iff_modEq_lcm]
    unfold Coeff.atom
    by_cases hd : n*n ≡ n*N [MOD d] <;> by_cases he : n*n ≡ n*N [MOD e] <;> simp [hd,he]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem one (hs : Shape N D A) (hp : Principal C N D A) (he : Even N) (hz : 1 ≤ z)
    (hb : ((z^2:ℕ):ℝ) ≤ sqrt N) (hh : 0 ≤ H) (h : quiet N (z^2) D A H)
    (hd : d ∈ Icc 1 z) (hi : e ∈ Icc 1 z) :
    let w := coeffs he hz
    (∑ n ∈ D, w.atom N d n * w.atom N e n) -
      (∑ n ∈ A, w.atom N d n * w.atom N e n) ≤ H + tolerance C N + ((z^2:ℕ):ℝ) := by
  let w := coeffs he hz
  dsimp only
  rw [product,product,← sub_mul]
  have ht : 0 ≤ tolerance C N := by
    unfold tolerance
    have := Real.log_natCast_nonneg N
    positivity
  have h0 : 0 ≤ H + tolerance C N + ((z^2:ℕ):ℝ) := by positivity
  by_cases hq : w.coeff d * w.coeff e = 0
  · rw [show (coeffs he hz).coeff d * (coeffs he hz).coeff e = 0 from hq,mul_zero]
    exact h0
  have h₁ : Squarefree d := by by_contra h';exact hq (by simp [w,coeffs,coef,h'])
  have h₂ : Squarefree e := by by_contra h';exact hq (by simp [w,coeffs,coef,h'])
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  obtain ⟨he₁,he₂⟩ := mem_Icc.mp hi
  have hg : good z.primesLE := fun _ hx => (Nat.mem_primesLE.mp hx).2
  have hw := hg.sq.squarefree_of_dvd (Nat.lcm_dvd (divides h₁ hd₂) (divides h₂ he₂))
  have hu : d.lcm e ≤ z^2 := (Nat.lcm_le_mul hd₁ he₁).trans (by rw [sq];exact Nat.mul_le_mul hd₂ he₂)
  have hx := BeaconCells.compare hs hp (Nat.lcm_pos hd₁ he₁) hu hb hw hh h
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right
    (abs_nonneg _) (w.bound e hi)).trans (w.bound d hd))).trans hx

theorem transfer (hs : Shape N D A) (hp : Principal C N D A) (he : Even N) (hz : 1 ≤ z)
    (hb : ((z^2:ℕ):ℝ) ≤ sqrt N) (hh : 0 ≤ H) (h : quiet N (z^2) D A H) :
    let k := (coeffs he hz).kernel N
    ∑ n ∈ D, k.weight n ≤ (∑ n ∈ A, k.weight n) +
      ((z^2:ℕ):ℝ) * (H + tolerance C N + ((z^2:ℕ):ℝ)) := by
  let w := coeffs he hz
  have expan (n : ℕ) : (w.kernel N).weight n =
      ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, w.atom N d n * w.atom N e n := by
    rw [Coeff.value,sq,Coeff.linear,sum_mul]
    simp only [mul_sum]
  change ∑ n ∈ D, (w.kernel N).weight n ≤ (∑ n ∈ A, (w.kernel N).weight n) + _
  simp_rw [expan]
  rw [sum_comm,sum_comm (s:=A),← sub_le_iff_le_add',← sum_sub_distrib]
  let F := H + tolerance C N + ((z^2:ℕ):ℝ)
  refine (sum_le_sum (g:=fun _ => ∑ _e ∈ Icc 1 z, F) fun d hd => ?_).trans ?_
  · rw [sum_comm,sum_comm (s:=A),← sum_sub_distrib]
    exact sum_le_sum (fun e hi => one hs hp he hz hb hh h hd hi)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow]
  unfold F
  push_cast
  ring_nf
  exact le_rfl

end
end BeaconTransfer
