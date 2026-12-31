import GoldbachAvoidRows

/-!
# A uniform two-sided sieve with a tunable number of congruence splits
-/

namespace AvoidError
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows

def delta (N : ℕ) (P : Finset ℕ) (R : Table) (m a : ℕ) :=
  ((left N P R m a).card:ℝ) - (N:ℝ)/m * density P R

def budget (N : ℕ) (P : Finset ℕ) (R : Table) (m : ℕ) (Y : ℝ) (k : ℕ) :=
  growth P R * ((N:ℝ)/m/2^k + Y^k)

theorem start {N m : ℕ} {P : Finset ℕ} {R : Table} (hm : 1 ≤ m) (a : ℕ) (Y : ℝ)
    (hr : ∀ p ∈ P, 0 < p ∧ R p ⊆ range p) :
    |delta N P R m a| ≤ budget N P R m Y 0 := by
  have h₀ : 0 ≤ density P R :=
    prod_nonneg fun p hp => sub_nonneg.mpr (rate (hr p hp).1 (hr p hp).2).2
  have h₁ : density P R ≤ 1 := by
    have h : density P R ≤ ∏ _p ∈ P, (1:ℝ) :=
      prod_le_prod₀ (fun p hp => sub_nonneg.mpr (rate (hr p hp).1 (hr p hp).2).2)
        (fun p hp => sub_le_self _ (rate (hr p hp).1 (hr p hp).2).1)
    simpa using h
  have h₂ : 1 ≤ growth P R := by
    have h : (∏ _p ∈ P, (1:ℝ)) ≤ growth P R :=
      prod_le_prod₀ (by intros; norm_num)
        (fun p hp => le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (rate (hr p hp).1 (hr p hp).2).1))
    simpa using h
  have hs : left N P R m a ⊆ left N ∅ R m a := by
    intro n hn
    obtain ⟨hn,hna,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,hna,by simp [avoids]⟩
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  have h := (abs_le.mp (AvoidRows.count (N:=N) hm a R)).2
  rw [budget,pow_zero,pow_zero,div_one]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h₂)
  rw [delta,abs_le]
  have hp : 0 ≤ (N:ℝ)/m := by positivity
  constructor
  · linarith only [mul_le_of_le_one_right hp h₁,Nat.cast_nonneg (α:=ℝ) (left N P R m a).card]
  · linarith only [hu,h,mul_nonneg hp h₀]

theorem add_cost {m p : ℕ} (N : ℕ) (P : Finset ℕ) (R : Table) {Y : ℝ} (k : ℕ)
    (hp : p ∉ P) (hp' : 0 < p) (hy : (p:ℝ) ≤ Y) :
    budget N P R m Y (k+1) + (R p).card * budget N P R (m*p) Y k ≤
      budget N (insert p P) R m Y (k+1) := by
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
    mul_le_mul_of_nonneg_left hb hg]

theorem chop {m p : ℕ} (N : ℕ) (P : Finset ℕ) (R : Table) (a : ℕ)
    (hp : p ∉ P) (hc : m.Coprime p) (hr : R p ⊆ range p) :
    ∃ b : ℕ → ℕ, delta N (insert p P) R m a =
      delta N P R m a - ∑ r ∈ R p, delta N P R (m*p) (b r) := by
  obtain ⟨b,hb⟩ := AvoidRows.split N P R a hc hr
  refine ⟨b,?_⟩
  have he : density (insert p P) R = (1-freq R p)*density P R := prod_insert hp
  unfold delta
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_mul,freq]
  rw [← hb]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end AvoidError
