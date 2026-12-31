import GoldbachMaskSplit

/-!
# A discrepancy bound for a single progression and its recursive subdivisions
-/

namespace MaskBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows MaskSplit CharacterEnergy

def budget (N : ℕ) (H : ℝ) (P : Finset ℕ) (R : Table) (m : ℕ) (Y : ℝ) (k : ℕ) :=
  growth P R * ((N:ℝ)/m/2^k + H * Y^k)

theorem ge (P : Finset ℕ) (R : Table) : 1 ≤ growth P R := by
  have h : (∏ _p ∈ P, (1:ℝ)) ≤ growth P R :=
    prod_le_prod₀ (by intros; norm_num)
      (fun _ _ => le_add_of_nonneg_right (by unfold freq; positivity))
  simpa using h

theorem first {N m : ℕ} {D A : Finset ℕ} (hs : Shape N D A)
    (P : Finset ℕ) (R : Table) (a : ℕ) (hm : 1 ≤ m) :
    |gap D A P R m a| ≤ (N:ℝ)/m + 1 := by
  have h {U : Finset ℕ} (hu : ∀ n ∈ U, n < N) :
      ((cut U P R m a).card:ℝ) ≤ (N:ℝ)/m + 1 := by
    have hi : cut U P R m a ⊆ UniformSieve.cell N m (a % m) := by
      intro n hn
      obtain ⟨hn,ha,_⟩ := mem_filter.mp hn
      exact UniformSieve.mem_cell.mpr ⟨hu n hn,ha⟩
    exact (Nat.cast_le.mpr (card_le_card hi)).trans
      (UniformSieve.cell_bounds (Nat.mod_lt a hm)).2
  rw [MaskSplit.gap,abs_sub_le_iff]
  exact ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (h (fun n hn => (hs.1 n hn).2)),
    (sub_le_self _ (Nat.cast_nonneg _)).trans (h (fun n hn => (hs.2.1 n hn).2.1))⟩

theorem empty {C : ℝ} {N m : ℕ} {D A : Finset ℕ} (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (R : Table) (a : ℕ) (hm : 1 ≤ m)
    (hQ : (m:ℝ) ≤ sqrt N) : |gap D A ∅ R m a| ≤ 4*tolerance C N := by
  have he (U : Finset ℕ) : cut U ∅ R m a = fiber m (a % m) U := by
    ext n
    simp only [cut,fiber,mem_filter]
    simp [avoids,Nat.ModEq]
  have h := RootTransfer.energy hc hl hs ht hm hQ
  have h₁ := (single_le_sum (f:=fun r => (gapAt m D A r)^2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (Nat.mod_lt a hm))).trans h
  rw [MaskSplit.gap,he,he]
  change |gapAt m D A (a % m)| ≤ _
  have hp : 0 ≤ tolerance C N := by
    have := zero_le_one.trans hl
    unfold tolerance
    positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem add_cost {m p : ℕ} (N : ℕ) {H : ℝ} (hH : 0 ≤ H) (P : Finset ℕ) (R : Table) {Y : ℝ} (k : ℕ)
    (hp : p ∉ P) (hp' : 0 < p) (hy : (p:ℝ) ≤ Y) :
    budget N H P R m Y (k+1) + (R p).card * budget N H P R (m*p) Y k ≤
      budget N H (insert p P) R m Y (k+1) := by
  have hh : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'
  have hY := hh.trans_le hy
  have hg : 0 ≤ growth P R := prod_nonneg fun q _ => by unfold freq; positivity
  have hb : ((R p).card:ℝ) * Y^k ≤ 2*freq R p * Y^(k+1) := by
    rw [pow_succ',← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h : ((R p).card:ℝ) = freq R p * p := (div_mul_cancel₀ _ hh.ne').symm
    exact h.trans_le (mul_le_mul (le_mul_of_one_le_left (by unfold freq; positivity)
      (by norm_num)) hy hh.le (by unfold freq; positivity))
  have hd : (R p).card * ((N:ℝ)/(m*p:ℕ)/2^k) =
      2*freq R p * ((N:ℝ)/m/2^(k+1)) := by
    rw [Nat.cast_mul,freq,pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have he : growth (insert p P) R = (1+2*freq R p)*growth P R := prod_insert hp
  unfold budget
  rw [he]
  linarith only [congrArg (fun x => growth P R * x) hd,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hH) hg]

end
end MaskBudget
