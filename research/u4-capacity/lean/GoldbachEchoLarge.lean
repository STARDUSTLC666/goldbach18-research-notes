import GoldbachEchoPairs

/-!
# Aggregate absolute error for independently chosen shifted classes
-/

namespace EchoLarge
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoPairs EchoSelect PrismRows

variable {N Q p : ℕ} {X Y P : Finset ℕ}

theorem at_prime (X Y : Finset ℕ) (hp : p.Prime) (a : ℕ) :
    (scaled X Y p a - (X.card:ℝ)*Y.card)^2 ≤ energy X p * energy Y p := by
  have hr : rest 1 p = {p} := by
    ext d
    simp only [rest,hp.divisors,mem_filter,mem_insert,mem_singleton,Nat.dvd_one]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,h.symm ▸ hp.ne_one⟩⟩
  have h := EchoPairs.bound X Y hp.pos 1 a
  rwa [Nat.gcd_one_right,EchoPairs.base,mass,mass,hr,sum_singleton,sum_singleton] at h

theorem sum_over (hx : X ⊆ range N) (hn : 1 ≤ N) (hq : 1 ≤ Q) (hp : P ⊆ Q.primesLE) :
    ∑ p ∈ P, energy X p ≤ ((N:ℝ)+(Q:ℝ)^2)*X.card := by
  refine le_trans ?_ (PrismRows.large hx hn hq)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => PrismRows.nonneg _ _)
  intro p hh
  obtain ⟨hv,hpr⟩ := Nat.mem_primesLE.mp (hp hh)
  exact mem_Icc.mpr ⟨hpr.pos,hv⟩

theorem aggregate (hx : X ⊆ range N) (hy : Y ⊆ range N) (hn : 1 ≤ N) (hq : 1 ≤ Q)
    (hp : P ⊆ Q.primesLE) (a : ℕ → ℕ) :
    (∑ p ∈ P, |scaled X Y p (a p) - (X.card:ℝ)*Y.card|)^2 ≤
      ((N:ℝ)+(Q:ℝ)^2)^2 * ((X.card:ℝ)*Y.card) := by
  have h (p : ℕ) (h : p ∈ P) : |scaled X Y p (a p) - (X.card:ℝ)*Y.card|^2 ≤
      energy X p * energy Y p := by
    rw [sq_abs]
    exact at_prime X Y (Nat.mem_primesLE.mp (hp h)).2 _
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul P
    (fun _ _ => PrismRows.nonneg X _) (fun _ _ => PrismRows.nonneg Y _) h).trans ?_
  exact (mul_le_mul (sum_over hx hn hq hp) (sum_over hy hn hq hp)
    (sum_nonneg fun _ _ => PrismRows.nonneg _ _) (by positivity)).trans_eq (by ring)

theorem costly (hx : X ⊆ range N) (hy : Y ⊆ range N) (hn : 1 ≤ N) (hq : 1 ≤ Q)
    (hp : P ⊆ Q.primesLE) {b : ℝ} (hb : 0 ≤ b) (a : ℕ → ℕ)
    (ha : b*((X.card:ℝ)*Y.card) ≤ ∑ p ∈ P, |scaled X Y p (a p) - (X.card:ℝ)*Y.card|) :
    b^2 * ((X.card:ℝ)*Y.card) ≤ ((N:ℝ)+(Q:ℝ)^2)^2 := by
  rcases (show 0 ≤ (X.card:ℝ)*Y.card by positivity).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact sq_nonneg _
  apply le_of_mul_le_mul_right _ hz
  rw [mul_assoc,← sq,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) ha 2).trans (aggregate hx hy hn hq hp a)

end
end EchoLarge
