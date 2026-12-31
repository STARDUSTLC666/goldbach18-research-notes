import GoldbachProductSeries

/-!
# Transferring short periodic expansions and evaluating them in a progression
-/

namespace ProductTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductSeries ProductMean PeriodAverage

theorem transfer {C : ℝ} {N P B Q : ℕ} {D A : Finset ℕ} {f : ℕ → ℝ}
    (hs : Shape N D A) (ht : Tests C N D A) (hb : (Q:ℝ) ≤ sqrt N)
    (h : series P B Q f) :
    ∑ n ∈ D, f n ≤ (∑ n ∈ A, f n) + (B:ℝ)*Q*(tolerance C N+1) := by
  obtain ⟨ι,I,g,hb₁,he,hu⟩ := h
  have h₀ : 0 ≤ tolerance C N := by
    have := Real.log_natCast_nonneg N
    unfold tolerance
    positivity
  have hh (i : ι) (hi : i ∈ I) :
      (∑ n ∈ D, g i n) - ∑ n ∈ A, g i n ≤ Q * (tolerance C N+1) := by
    obtain ⟨hg,q,hq,hq',_,hp⟩ := hu i hi
    have hq₁ : (q:ℝ) ≤ Q := Nat.cast_le.mpr hq'
    refine (component_transfer hs ht hq (hq₁.trans hb) hp hg).trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right hq₁ (by positivity)
  simp_rw [he]
  rw [sum_comm,sum_comm (s:=A),← sub_le_iff_le_add',← sum_sub_distrib]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  gcongr

def onRow (m r : ℕ) (f : ℕ → ℝ) (n : ℕ) := if n % m = r then f n else 0

theorem row_mean {P m r : ℕ} {f : ℕ → ℝ} (hp : 0 < P) (hm : 0 < m)
    (hr : r < m) (hc : m.Coprime P) (hf : PeriodicAt P f) :
    mean (m*P) (onRow m r f) = mean P f / m := by
  let u := fun n : ℕ => if n % m = r then (1:ℝ) else 0
  have hu : PeriodicAt m u := by
    intro a b e
    unfold u
    rw [show a % m = b % m from e]
  have h : mean m u = 1 / (m:ℝ) := by
    have he (n : ℕ) (hn : n ∈ range m) : u n = if n = r then (1:ℝ) else 0 := by
      simp only [u,Nat.mod_eq_of_lt (mem_range.mp hn)]
    rw [mean,sum_congr rfl he]
    simp [hr]
  have he : onRow m r f = fun n => u n * f n := by
    funext n
    simp [onRow,u,ite_mul]
  rw [he,separate hm hp hc hu hf,h]
  ring

end
end ProductTransfer
