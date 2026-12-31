import GoldbachPatternRemaining

/-!
# Averages and projections onto congruence classes

The auxiliary complete period may be arbitrarily large. Only pairwise
products of moduli will be used to estimate boundary terms.
-/

namespace PeriodAverage
open Finset Real PeriodicSieve ProfileDivisors DivisorMoments
open scoped Classical
noncomputable section

def project (d e : ℕ) (g : ℕ → ℝ) (n : ℕ) := mean e fun x => g (n + d*x)

theorem lift {P d : ℕ} {f : ℕ → ℝ} (hp : 0 < P) (hd : 0 < d)
    (hdp : d ∣ P) (hf : PeriodicAt d f) : mean P f = mean d f := by
  obtain ⟨k,rfl⟩ := hdp
  have hk : 0 < k := Nat.pos_of_mul_pos_left hp
  have h (m : ℕ) : ∑ x ∈ range (d*m), f x = m * ∑ x ∈ range d, f x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_add_one,add_mul,one_mul]
      congr 1
      exact sum_congr rfl fun x _ => hf _ _ (by simp [Nat.ModEq,Nat.add_mod])
  unfold mean
  rw [h k,Nat.cast_mul]
  field_simp

theorem periodic {d e : ℕ} (he : 0 < e) {g : ℕ → ℝ} (hg : PeriodicAt e g) :
    PeriodicAt d (project d e g) := by
  have h (n b : ℕ) : project d e g (n+d*b) = project d e g n := by
    have hp : PeriodicAt e (fun x => g (n+d*x)) :=
      fun _ _ h => hg _ _ ((h.mul_left d).add_left n)
    exact (show project d e g (n+d*b) =
      mean e (fun x => g (n+d*(x+b))) from by
        unfold project
        congr 1
        funext x
        ring_nf).trans (ClassProgression.shifted_mean he hp)
  have h' (n : ℕ) : project d e g n = project d e g (n % d) := by
    simpa only [Nat.mod_add_div] using h (n % d) (n/d)
  intro a b hab
  rw [h' a,h' b,show a % d = b % d from hab]

theorem shared {d e : ℕ} (he : 0 < e) {g : ℕ → ℝ} (hg : PeriodicAt e g) :
    PeriodicAt (d.gcd e) (project d e g) := by
  intro a b hab
  obtain ⟨k,h₁,h₂⟩ := Nat.chineseRemainder' hab
  rw [← periodic he hg k a h₁]
  unfold project mean
  congr 1
  exact sum_congr rfl fun x _ => hg _ _ (h₂.add_right _)

theorem paired {P d e : ℕ} (hp : 0 < P) (he : 0 < e)
    (hdp : d ∣ P) (hep : e ∣ P) {f g : ℕ → ℝ} (hf : PeriodicAt d f) (hg : PeriodicAt e g) :
    mean P (fun n => f n * project d e g n) = mean P (fun n => f n * g n) := by
  have ht : PeriodicAt P (fun n => f n * g n) :=
    fun a b h => congrArg₂ (· * ·) (hf a b (h.of_dvd hdp)) (hg a b (h.of_dvd hep))
  have h (x : ℕ) : mean P (fun n => f n * g (n+d*x)) = mean P (fun n => f n * g n) := by
    refine Eq.trans ?_ (ClassProgression.shifted_mean (b:=d*x) hp ht)
    congr 1
    funext n
    rw [hf (n+d*x) n (by simp [Nat.ModEq,Nat.add_mod])]
  have t : mean e (fun x => mean P (fun n => f n * g (n+d*x))) =
      mean P (fun n => f n * g n) := by
    simp only [h]
    rw [mean,sum_const,card_range,nsmul_eq_mul]
    field_simp
  refine Eq.trans ?_ t
  unfold project mean
  simp_rw [← mul_div_assoc,mul_sum]
  rw [← sum_div,← sum_div,sum_comm]
  ring

def raw (N : ℕ) (f : ℕ → ℝ) (d n : ℕ) :=
  (d:ℝ) * ∑ a ∈ range N, if a % d = n % d then f a else 0

theorem raw_periodic (N d : ℕ) (f : ℕ → ℝ) : PeriodicAt d (raw N f d) := by
  intro a b h
  unfold raw
  rw [show a % d = b % d from h]

theorem reproduce {P d : ℕ} (hp : 0 < P) (hd : 0 < d) (hdp : d ∣ P)
    (N : ℕ) (f : ℕ → ℝ) {g : ℕ → ℝ} (hg : PeriodicAt d g) :
    mean P (fun n => raw N f d n * g n) = ∑ a ∈ range N, f a * g a := by
  rw [lift hp hd hdp (fun a b h => congrArg₂ (· * ·) (raw_periodic N d f a b h) (hg a b h))]
  unfold mean raw
  simp_rw [mul_assoc,← mul_sum,sum_mul]
  rw [sum_comm,mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (a % d) (mem_range.mpr (Nat.mod_lt _ hd))]
  · rw [Nat.mod_mod,ite_eq_left rfl,hg (a % d) a (Nat.mod_modEq _ _)]
  intro b hb hne
  rw [Nat.mod_eq_of_lt (mem_range.mp hb),ite_eq_right (Ne.symm hne),zero_mul]

end
end PeriodAverage
