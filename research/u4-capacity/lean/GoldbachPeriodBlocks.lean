import GoldbachPeriodAverage

/-!
# Orthogonal blocks of the congruence sums

Möbius inversion separates the contribution at d from all proper divisors.
-/

namespace PeriodBlocks
open Finset Real PeriodicSieve ProfileDivisors DivisorMoments PeriodAverage
open scoped Classical
noncomputable section

def block (N : ℕ) (f : ℕ → ℝ) (d n : ℕ) :=
  ProfileDivisors.coef (fun x => raw N f x.2 x.1) n d

def pair (P : ℕ) (f g : ℕ → ℝ) := mean P fun n => f n * g n

def energy (N : ℕ) (f : ℕ → ℝ) (d : ℕ) := pair d (block N f d) (block N f d)

theorem sum_block (N : ℕ) (f : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∑ j ∈ d.divisors, block N f j n = raw N f d n :=
  inversion (fun x => raw N f x.2 x.1) n hd

theorem block_period (N : ℕ) (f : ℕ → ℝ) (d : ℕ) : PeriodicAt d (block N f d) := by
  intro a b h
  unfold block ProfileDivisors.coef
  refine sum_congr rfl fun u hu => ?_
  have hd : u.2 ∣ d := ⟨u.1,(Nat.mem_divisorsAntidiagonal.mp hu).1.symm.trans (Nat.mul_comm _ _)⟩
  dsimp only
  rw [raw_periodic N u.2 f a b (h.of_dvd hd)]

theorem pair_sum (N : ℕ) (f g : ℕ → ℝ) (P : ℕ) {d : ℕ} (hd : 0 < d) :
    ∑ j ∈ d.divisors, pair P (block N f j) g = pair P (raw N f d) g := by
  unfold pair mean
  rw [← sum_div,sum_comm]
  simp_rw [← sum_mul,sum_block N f hd]

theorem common {d e P : ℕ} (hp : 0 < P) (hd : 0 < d) (he : 0 < e)
    (hdp : d ∣ P) (hep : e ∣ P) (N : ℕ) (f : ℕ → ℝ) {g : ℕ → ℝ}
    (hg : PeriodicAt e g) :
    pair P (raw N f d) g = pair P (raw N f (d.gcd e)) g := by
  let j := d.gcd e
  have hj : 0 < j := Nat.gcd_pos_of_pos_left _ hd
  have hv : j ∣ d := Nat.gcd_dvd_left _ _
  have hs : PeriodicAt j (project d e g) := shared he hg
  unfold pair
  rw [← paired hp he hdp hep (raw_periodic N d f) hg,
    ← paired hp he hdp hep (f:=raw N f j)
      (fun a b h => raw_periodic N j f a b (h.of_dvd hv)) hg,
    reproduce hp hd hdp N f (fun a b h => hs a b (h.of_dvd hv)),
    reproduce hp hj (hv.trans hdp) N f hs]

theorem orthogonal {d e P : ℕ} (hp : 0 < P) (hd : 0 < d) (he : 0 < e)
    (hdp : d ∣ P) (hep : e ∣ P) (N : ℕ) (f : ℕ → ℝ) {g : ℕ → ℝ}
    (hg : PeriodicAt e g) (hne : ¬d ∣ e) : pair P (block N f d) g = 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hj := Nat.gcd_pos_of_pos_left e hd
    have hs : (d.gcd e).divisors ⊆ d.divisors :=
      Nat.divisors_subset_of_dvd hd.ne' (Nat.gcd_dvd_left _ _)
    let H := fun j => pair P (block N f j) g
    have h₀ : ∑ j ∈ d.divisors \ (d.gcd e).divisors, H j = 0 := by
      rw [sum_sdiff_eq_sub hs]
      unfold H
      rw [pair_sum N f g P hd,pair_sum N f g P hj,common hp hd he hdp hep N f hg,sub_self]
    have hm : d ∈ d.divisors \ (d.gcd e).divisors := Finset.mem_sdiff.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩,fun h =>
        hne ((Nat.dvd_of_mem_divisors h).trans (Nat.gcd_dvd_right _ _))⟩
    rw [sum_eq_single_of_mem d hm] at h₀
    · exact h₀
    intro j hj' hne'
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj'
    have hjd := Nat.dvd_of_mem_divisors h₁
    exact ih j (lt_of_le_of_ne (Nat.le_of_dvd hd hjd) hne') (Nat.pos_of_mem_divisors h₁)
      (hjd.trans hdp) (fun h => h₂ (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hjd h,hj.ne'⟩))

theorem diagonal {d e P : ℕ} (hp : 0 < P) (hd : 0 < d) (he : 0 < e)
    (hdp : d ∣ P) (hep : e ∣ P) (N : ℕ) (f : ℕ → ℝ) :
    pair P (block N f d) (block N f e) = if d = e then energy N f d else 0 := by
  split
  next h =>
    subst e
    exact PeriodAverage.lift hp hd hdp (fun a b h =>
      congrArg₂ (· * ·) (block_period N f d a b h) (block_period N f d a b h))
  next h =>
    by_cases hh : d ∣ e
    · have hv : ¬ e ∣ d := fun h' => h (Nat.dvd_antisymm hh h')
      have ht : pair P (block N f d) (block N f e) = pair P (block N f e) (block N f d) :=
        congrArg (mean P) (funext fun _ => mul_comm _ _)
      exact ht.trans (orthogonal hp he hd hep hdp N f (block_period N f d) hv)
    exact orthogonal hp hd he hdp hep N f (block_period N f e) hh

theorem exact_energy {d : ℕ} (hd : 0 < d) (N : ℕ) (f : ℕ → ℝ) :
    energy N f d = ∑ a ∈ range N, f a * block N f d a := by
  have h := pair_sum N f (block N f d) d hd
  rw [show pair d (raw N f d) (block N f d) = _ from
    reproduce hd hd (dvd_refl d) N f (block_period N f d)] at h
  refine Eq.trans ?_ h
  rw [sum_eq_single_of_mem d (Nat.mem_divisors.mpr ⟨dvd_refl d,hd.ne'⟩)]
  · rfl
  intro j hj hn
  rw [diagonal hd (Nat.pos_of_mem_divisors hj) hd (Nat.dvd_of_mem_divisors hj)
    (dvd_refl d),ite_eq_right hn]

end
end PeriodBlocks
