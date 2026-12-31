import GoldbachPeelRemaining

/-!
# A complete period for products of independent local functions
-/

namespace ProductMean
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PrimeFamilies PeriodAverage

theorem separate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    {f g : ℕ → ℝ} (hf : PeriodicAt a f) (hg : PeriodicAt b g) :
    mean (a*b) (fun n => f n * g n) = mean a f * mean b g := by
  have hp := Nat.mul_pos ha hb
  have hj (n : ℕ) : project a b g n = mean b g := by
    have h : PeriodicAt b (fun r => g (r+n)) := fun _ _ e => hg _ _ (e.add_right _)
    unfold project
    simp_rw [add_comm n]
    rw [mean_mul hb hc h, ClassProgression.shifted_mean hb hg]
  rw [← paired hp hb (dvd_mul_right _ _) (dvd_mul_left _ _) hf hg]
  simp_rw [hj]
  rw [← lift hp ha (dvd_mul_right _ b) hf]
  unfold mean
  rw [← sum_mul]
  ring

def tensor (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (n : ℕ) := ∏ p ∈ P, f p n

theorem period {P : Finset ℕ} {f : ℕ → ℕ → ℝ} (h : ∀ p ∈ P, PeriodicAt p (f p)) :
    PeriodicAt (value P) (tensor P f) :=
  fun _ _ e => prod_congr rfl fun p hp => h p hp _ _ (e.of_dvd (dvd_prod_of_mem id hp))

theorem formula {P : Finset ℕ} (hp : good P) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ P, PeriodicAt p (f p)) :
    mean (value P) (tensor P f) = ∏ p ∈ P, mean p (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [value,tensor,mean]
  | @insert p P hn ih =>
    have hpr := hp p (mem_insert_self _ _)
    have hP := hp.sub (subset_insert p P)
    have hF := fun q (hq : q ∈ P) => hf q (mem_insert_of_mem hq)
    have hc : p.Coprime (value P) := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes hpr (hP q hq)).mpr fun he => hn (he.symm ▸ hq))
    have he : tensor (insert p P) f = fun n => f p n * tensor P f n :=
      funext fun _ => prod_insert hn
    rw [he,show value (insert p P) = p * value P by simp [value,hn],
      separate hpr.pos hP.pos hc (hf p (mem_insert_self _ _)) (period hF), ih hP hF,
      prod_insert hn]

theorem average_sum {ι : Type} (I : Finset ι) (f : ι → ℕ → ℝ) (P : ℕ) :
    mean P (fun n => ∑ i ∈ I, f i n) = ∑ i ∈ I, mean P (f i) := by
  unfold mean
  rw [sum_comm,sum_div]

theorem monotone {f g : ℕ → ℝ} (P : ℕ) (h : ∀ n, f n ≤ g n) : mean P f ≤ mean P g :=
  div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n) (Nat.cast_nonneg _)

end
end ProductMean
