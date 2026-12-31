import GoldbachFreeTarget

/-!
# Transferring the whole family of row-dependent Selberg weights at once
-/

namespace FreeTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeTarget SquareSieve SieveDiagonal MarkedUniform

variable {z : ℕ} (hz : 1 ≤ z) (m : ℕ) {f : ℕ → Rule} (a : ∀ r, Model z (f r))

def weight (n : ℕ) := ((a (n % m)).kern hz).weight (n/m)

theorem nonneg (n : ℕ) : 0 ≤ weight hz m a n :=
  ((a (n % m)).kern hz).positive (n/m)

def packetAt (d e r i : ℕ) : ℝ :=
  let t := a r
  let w := coeffs t.even hz
  w.atom t.M d (i+t.b) * w.atom t.M e (i+t.b)

def component (d e n : ℕ) : ℝ := packetAt hz a d e (n % m) (n/m)

theorem expansion (n : ℕ) :
    weight hz m a n = ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, component hz m a d e n := by
  let t := a (n % m)
  let w := coeffs t.even hz
  change (w.kernel t.M).weight (n/m+t.b) = _
  rw [Coeff.value,sq,Coeff.linear,sum_mul]
  simp only [mul_sum]
  rfl

theorem periodic (d e : ℕ) : PeriodicAt (m*(d*e)) (component hz m a d e) := by
  intro x y h
  have hr : x % m = y % m := h.of_dvd (dvd_mul_right m _)
  have hv := SliceKernel.divide h
  unfold component
  rw [hr]
  let t := a (y % m)
  let w := coeffs t.even hz
  exact congrArg₂ (· * ·)
    (w.atom_period t.M d _ _ ((hv.of_dvd (dvd_mul_right d e)).add_right t.b))
    (w.atom_period t.M e _ _ ((hv.of_dvd (dvd_mul_left e d)).add_right t.b))

theorem bounded {d e : ℕ} (hd : d ∈ Icc 1 z) (he : e ∈ Icc 1 z) (n : ℕ) :
    |component hz m a d e n| ≤ 1 := by
  let t := a (n % m)
  let w := coeffs t.even hz
  unfold component packetAt
  rw [abs_mul]
  exact (mul_le_mul (w.atom_bound _ _ hd) (w.atom_bound _ _ he) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

def selected (m : ℕ) (R S : Finset ℕ) := S.filter (fun n => n % m ∈ R)

theorem restricted {C : ℝ} {N q : ℕ} {D A : Finset ℕ} {g : ℕ → ℝ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A)
    (hq : 0 < q) (hQ : (q:ℝ) ≤ sqrt N) (hmq : m ∣ q) (R : Finset ℕ)
    (hg : PeriodicAt q g) (hb : ∀ n, |g n| ≤ 1) :
    |(∑ d ∈ selected m R D, g d) - (∑ b ∈ selected m R A, g b)| ≤
      4 * sqrt q * tolerance C N * 1 := by
  simp only [selected,sum_filter]
  apply RootTransfer.periodic hc hl hs ht hq hQ
  · intro i j he
    simp only [show i % m = j % m from he.of_dvd hmq,hg i j he]
  · intro n
    split
    · exact hb n
    simp

theorem transfer (R : Finset ℕ) {C : ℝ} {N : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A)
    (hm : 1 ≤ m) (hm' : m ≤ level N ^ 3) (hz' : z^2 ≤ level N) :
    (∑ d ∈ selected m R D, weight hz m a d) - (∑ b ∈ selected m R A, weight hz m a b) ≤
      4 * (level N:ℝ)^4 * (tolerance C N + 1) := by
  let X := level N
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (one_le_pow₀ hz).trans hz'
  have hp : 0 ≤ tolerance C N := by
    unfold tolerance
    have := zero_le_one.trans hl
    positivity
  have h (d : ℕ) (hd : d ∈ Icc 1 z) (e : ℕ) (he : e ∈ Icc 1 z) :
      (∑ n ∈ selected m R D, component hz m a d e n) -
        (∑ n ∈ selected m R A, component hz m a d e n) ≤
        4 * (X:ℝ)^2 * tolerance C N := by
    have hq : 0 < m*(d*e) :=
      Nat.mul_pos hm (Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1)
    have hde : d*e ≤ X := (Nat.mul_le_mul (mem_Icc.mp hd).2 (mem_Icc.mp he).2).trans
      (by rw [← sq]; exact hz')
    have hQ : ((m*(d*e):ℕ):ℝ) ≤ (X:ℝ)^4 := by
      exact_mod_cast (show m*(d*e) ≤ X^4 from
        (Nat.mul_le_mul hm' hde).trans_eq (pow_succ X 3).symm)
    have hQ' := hQ.trans ((pow_le_pow_right₀ hx (by decide : 4 ≤ 8)).trans (level_power hn))
    have hroot : sqrt ((m*(d*e):ℕ):ℝ) ≤ (X:ℝ)^2 := by
      exact sqrt_le_iff.mpr ⟨by positivity,by rw [← pow_mul]; exact hQ⟩
    refine (le_abs_self _).trans ((restricted m hc hl hs ht hq hQ' (dvd_mul_right m _) R
      (periodic hz m a d e) (bounded hz m a hd he)).trans ?_)
    rw [mul_one]
    gcongr
  simp only [expansion]
  rw [sum_comm,sum_comm (s:=selected m R A),← sum_sub_distrib]
  refine (sum_le_sum (g:=fun _ => ∑ _e ∈ Icc 1 z, 4 * (X:ℝ)^2 * tolerance C N) (fun d hd => ?_)).trans ?_
  · rw [sum_comm,sum_comm (s:=selected m R A),← sum_sub_distrib]
    exact sum_le_sum (h d hd)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hzz : (z:ℝ)^2 ≤ X := by exact_mod_cast hz'
  calc
    _ = (z:ℝ)^2 * (4 * (X:ℝ)^2 * tolerance C N) := by ring
    _ ≤ (X:ℝ)^2 * (4 * (X:ℝ)^2 * (tolerance C N+1)) := by
      have := hzz.trans (le_self_pow₀ hx (by decide : 2 ≠ 0))
      gcongr
      linarith
    _ = _ := by unfold X; ring

end
end FreeTransfer
