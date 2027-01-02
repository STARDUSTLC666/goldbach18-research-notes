import GoldbachRelaySample

/-!
# A simultaneous bound for sparse subsets

Only the sums on the changed positions matter. Charge a common threshold
to each changed position and its exponential excess to the whole interval.
-/

namespace RelayTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

open PolarWalk RelaySample
variable {N m : ℕ} {l B : ℝ} {h : ℕ → ℝ} {s : List (ℕ → ℝ)}

theorem cutoff (x t : ℝ) : |x| ≤ t + mass x / exp t := by
  have he : exp |x| ≤ mass x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx];exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hx];exact le_add_of_nonneg_left (exp_pos _).le
  rw [← sub_le_iff_le_add']
  have hd : |x|-t ≤ exp (|x|-t) := by linarith only [Real.add_one_le_exp (|x|-t)]
  rw [exp_sub] at hd
  exact hd.trans (div_le_div_of_nonneg_right he (exp_pos _).le)

theorem budget (hl : 0 < log N) (hp : 1 ≤ log (log N))
    (hb : FanScale.J N ≤ B) (hm : log (log N) ≤ l^2*m)
    {x : ℕ → ℝ} (hx : PolarWalk.power N x ≤ 2*N*exp (4*l^2*m))
    {S : Finset ℕ} (hs : S ⊆ range N) (hk : (S.card:ℝ) ≤ B) :
    ∑ i ∈ S, |x i| ≤ 8*B*l^2*m := by
  let t := 4*l^2*m + 2*log (log N)
  have ht : 0 ≤ t := by unfold t;linarith only [hm,hp]
  have h₁ := sum_le_sum (s:=S) (fun i _ => cutoff (x i) t)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div] at h₁
  have h₂ : ∑ i ∈ S, mass (x i) ≤ 2*N*exp (4*l^2*m) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold mass;positivity)).trans hx
  have h₃ : 2*N*exp (4*l^2*m) / exp t = 2 * FanScale.J N := by
    rw [show t = 4*l^2*m + 2*log (log N) from rfl,exp_add,two_mul (log (log N)),
      exp_add,exp_log hl,FanScale.J]
    field_simp
  have h₄ := (div_le_div_of_nonneg_right h₂ (exp_pos t).le).trans_eq h₃
  have hh := (add_le_add (mul_le_mul_of_nonneg_right hk ht) h₄)
  have hn : 0 ≤ B := (Nat.cast_nonneg S.card).trans hk
  refine h₁.trans (hh.trans ?_)
  unfold t
  linarith only [hb,mul_le_mul_of_nonneg_left hm hn,mul_le_mul_of_nonneg_left hp hn]

theorem subset (hl : 0 < log N) (hp : 1 ≤ log (log N))
    (hb : FanScale.J N ≤ B) (hm : log (log N) ≤ l^2*m)
    (h₀ : 0 < l) (hs : s.length = m)
    (hx : PolarWalk.power N (PolarWalk.residual l h s) ≤ 2*N*exp (4*l^2*m))
    {S : Finset ℕ} (hu : S ⊆ range N) (hk : (S.card:ℝ) ≤ B) :
    |(∑ i ∈ S, s.sum i) - m*(∑ i ∈ S, h i)| ≤ 8*B*l*m := by
  have h₁ := (abs_sum_le_sum_abs _ _).trans (budget hl hp hb hm hx hu hk)
  have h₂ : ∑ i ∈ S, PolarWalk.residual l h s i =
      l*((∑ i ∈ S, s.sum i) - m*(∑ i ∈ S, h i)) := by
    simp only [PolarWalk.residual,hs,mul_sum,← sum_sub_distrib,mul_sub]
  rw [h₂,abs_mul,abs_of_pos h₀] at h₁
  apply le_of_mul_le_mul_left _ h₀
  linarith only [h₁]

theorem select (hl : 0 < log N) (hp : 1 ≤ log (log N))
    (hb : FanScale.J N ≤ B) (hm : log (log N) ≤ l^2*m)
    (h₀ : 0 < l) (ht : 2*l ≤ 1) (hh : mix N h) :
    ∃ I : Finset (Coord N), I.card ≤ m ∧
      ∀ D A, Shape N D A → (D.card:ℝ) ≤ B → ∀ T : ℝ,
      (∀ i ∈ I, ‖total D i.val - total A i.val‖ ≤ T) →
      (∑ k ∈ D, h k) - (∑ k ∈ A, h k) ≤ T + 16*B*l := by
  obtain ⟨s,hs,ha,hx⟩ := RelaySample.run hh h₀ ht m
  obtain ⟨I,hI,hq⟩ := identify ha
  refine ⟨I,hI.trans_eq hs,?_⟩
  intro D A hv hk T hT
  have h₁ := (abs_le.mp (subset hl hp hb hm h₀ hs hx (S:=D)
    (fun i hi => mem_range.mpr (hv.1 i hi).2) hk)).1
  have h₂ := (abs_le.mp (subset hl hp hb hm h₀ hs hx (S:=A)
    (fun i hi => mem_range.mpr (hv.2.1 i hi).2.1) (by rw [← hv.2.2.1];exact hk))).2
  have h₃ := hq D A T hT
  rw [hs] at h₃
  have hpos : 0 < (m:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le (hp.trans hm)) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [h₁,h₂,h₃]

end
end RelayTail
