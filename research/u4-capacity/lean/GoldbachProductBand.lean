import GoldbachProductTransfer

/-!
# A bound for nonnegative periodic sums on the semiprime band
-/

namespace ProductBand
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductSeries WeightedCore PrimeBand

theorem core_bound {N P B Q : ℕ} {A : Finset ℕ} {U E : ℝ} {f : ℕ → ℝ}
    (hf : series P B Q f) (hP : 0 < P) (hpos : ∀ n, 0 ≤ f n)
    (hN : (1:ℝ) < N) (hy : (Q:ℝ) ≤ lower U N) (hy' : 0 < lower U N)
    (hl : Real.log N/3 ≤ Real.log (lower U N))
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a < N ∧ ¬a.Prime)
    (hE : 0 ≤ E) (he : mean P f ≤ E) :
    ∑ a ∈ core U N A, f a ≤
      (6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower U N) (Real.sqrt N) +
      Real.sqrt N*((B:ℝ)*Q) := by
  let bandSet := band (lower U N) (Real.sqrt N)
  have hcov : ∀ a ∈ core U N A, ∃ p r : ℕ, p.Prime ∧ p ≤ r ∧ p*r = a ∧
      lower U N < p ∧ a ≤ N := by
    intro a h
    obtain ⟨hm,p,r,hp,_,hpr,heq,hlo,_⟩ := mem_core.mp h
    exact ⟨p,r,hp,hpr,heq,hlo,(ha a hm).2.1.le⟩
  refine (cover hy' hcov f hpos).trans ?_
  have hlog := Real.log_pos hN
  have row (p : ℕ) (hp : p ∈ bandSet) :
      ∑ r ∈ range (N/p+1), f (p*r) ≤
        (6*(N:ℝ)/Real.log N)*E*(Real.log p/p) + ((B:ℝ)*Q) := by
    obtain ⟨hlo,hup,hpr⟩ := (mem_band hy'.le (Real.sqrt_nonneg _)).mp hp
    have hp' : (0:ℝ) < p := hy'.trans hlo
    have hQ : Q < p := by exact_mod_cast hy.trans_lt hlo
    have hc (q : ℕ) (hq : 0 < q) (hle : q ≤ Q) : p.Coprime q :=
      hpr.coprime_iff_not_dvd.mpr fun e => (hle.trans_lt hQ).not_ge (Nat.le_of_dvd hq e)
    refine (interval hf hP _ hc).trans (add_le_add_left ?_ _)
    have hpN : (p:ℝ) ≤ N := hup.trans ((Real.sqrt_le_iff).mpr
      ⟨by positivity,by nlinarith⟩)
    have hR : ((N/p+1:ℕ):ℝ) ≤ 2*N/p := by
      rw [Nat.cast_add,Nat.cast_one]
      have hh : (1:ℝ) ≤ (N:ℝ)/p := (one_le_div hp').mpr hpN
      rw [mul_div_assoc]
      linarith [Nat.cast_div_le (α:=ℝ) (m:=N) (n:=p)]
    refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
    rw [mul_right_comm (6*(N:ℝ)/Real.log N)]
    refine mul_le_mul_of_nonneg_right (hR.trans ?_) hE
    have hpL := hl.trans (Real.log_le_log hy' hlo.le)
    field_simp
    linarith
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (band_size (y:=lower U N) (Real.sqrt_nonneg _)) (by positivity))

end
end ProductBand
