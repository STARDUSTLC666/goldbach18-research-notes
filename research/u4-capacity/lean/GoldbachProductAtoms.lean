import GoldbachProductMean

/-!
# Centered forbidden-residue indicators and their complete moments
-/

namespace ProductAtoms
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows

def bias (R : Table) (p n : ℕ) : ℝ :=
  freq R p - if n % p ∈ R p then 1 else 0

def atom (R : Table) (J : Finset ℕ) (p n : ℕ) : ℝ :=
  if p ∈ J then bias R p n else 1 - freq R p

theorem periodic (R : Table) (J : Finset ℕ) (p : ℕ) : PeriodicAt p (atom R J p) := by
  intro a b h
  unfold atom bias
  rw [show a % p = b % p from h]

theorem small {R : Table} {p : ℕ} (hp : 0 < p) (hr : R p ⊆ range p)
    (J : Finset ℕ) (n : ℕ) : |atom R J p n| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := rate hp hr
  rw [atom,abs_le]
  unfold bias
  split_ifs <;> constructor <;> linarith

theorem binary {R : Table} {p : ℕ} (hp : 0 < p) (hr : R p ⊆ range p)
    (a b : ℝ) : mean p (fun n => if n % p ∈ R p then a else b) =
      freq R p * a + (1 - freq R p) * b := by
  have he (n : ℕ) (hn : n ∈ range p) :
      (if n % p ∈ R p then a else b) = (if n ∈ R p then a-b else 0) + b := by
    rw [Nat.mod_eq_of_lt (mem_range.mp hn)]
    split <;> ring
  have hx : (range p).filter (fun n => n ∈ R p) = R p := by
    ext n
    exact mem_filter.trans ⟨And.right,fun h => ⟨hr h,h⟩⟩
  rw [mean,sum_congr rfl he,sum_add_distrib,← sum_filter,hx,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_range,freq]
  have := Nat.cast_pos (α:=ℝ) |>.mpr hp
  field_simp
  ring

theorem cross {R : Table} {p : ℕ} (hp : 0 < p) (hr : R p ⊆ range p)
    (J K : Finset ℕ) : mean p (fun n => atom R J p n * atom R K p n) =
      if (p ∈ J ↔ p ∈ K) then
        (1 - freq R p) * (if p ∈ J then freq R p else 1 - freq R p) else 0 := by
  let v (T : Finset ℕ) (x : ℝ) := if p ∈ T then freq R p - x else 1 - freq R p
  have h : (fun n => atom R J p n * atom R K p n) =
      fun n => if n % p ∈ R p then v J 1 * v K 1 else v J 0 * v K 0 := by
    funext n
    by_cases e : n % p ∈ R p <;> simp [atom,bias,v,e]
  rw [h,binary hp hr]
  by_cases hj : p ∈ J <;> by_cases hk : p ∈ K <;> simp [hj,hk,v] <;> ring

theorem fourth {R : Table} {p : ℕ} (hp : 0 < p) (hr : R p ⊆ range p) :
    mean p (fun n => (1 - freq R p + |bias R p n|)^4) ≤ 1 + 15 * freq R p := by
  obtain ⟨h₁,h₂⟩ := rate hp hr
  have he : (fun n => (1 - freq R p + |bias R p n|)^4) =
      fun n => if n % p ∈ R p then (2*(1-freq R p))^4 else 1 := by
    funext n
    by_cases h : n % p ∈ R p
    · simp only [bias,h,ite_true,abs_of_nonpos (sub_nonpos.mpr h₂)]
      ring
    simp only [bias,h,ite_false,sub_zero,abs_of_nonneg h₁]
    ring
  rw [he,binary hp hr]
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(1-freq R p))
    (by linarith : 2*(1-freq R p) ≤ 2) 4
  linarith only [mul_le_mul_of_nonneg_left h h₁]

end
end ProductAtoms
