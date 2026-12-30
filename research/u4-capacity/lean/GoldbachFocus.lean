import GoldbachChannel

/-!
# A finite set of relevant conductors

Start with the original moduli, and at each step allow multiplication by
one member of the list. This set is closed under divisors.
-/

namespace Focus
open Finset Filter Real TwistLevels TwistStats LocalStrip
open scoped Classical
noncomputable section

def levels (N : ℕ) (P : Finset ℕ) : ℕ → Finset ℕ
  | 0 => Icc 1 ⌊root N⌋₊
  | j+1 => levels N P j ∪ P.biUnion (fun p => (levels N P j).image (p*·))

def scope (N : ℕ) (P : Finset ℕ) (j q : ℕ) := q ∈ levels N P j

theorem step {N j q : ℕ} {P : Finset ℕ} (hq : scope N P j q) :
    scope N P (j+1) q := by
  rw [scope,levels]
  exact mem_union_left _ hq

theorem extend {N j q p : ℕ} {P : Finset ℕ} (hq : scope N P j q) (hp : p ∈ P) :
    scope N P (j+1) (p*q) := by
  rw [scope,levels]
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨q,hq,rfl⟩⟩)

theorem mono {N i j q : ℕ} {P : Finset ℕ} (h : i ≤ j) (hq : scope N P i q) :
    scope N P j q := by
  induction h with
  | refl => exact hq
  | step _ ih => exact step ih

theorem low {N q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ root N) (P : Finset ℕ) (j : ℕ) :
    scope N P j q :=
  mono (Nat.zero_le _) (by
    rw [scope,levels]
    exact mem_Icc.mpr ⟨NeZero.pos q,Nat.le_floor hq⟩)

theorem closed {N : ℕ} {P : Finset ℕ} (hp : band N (L N) P) (j : ℕ) :
    ClosedUnder (scope N P j) := by
  induction j with
  | zero =>
    intro q d hq hd
    rw [scope,levels,mem_Icc] at hq ⊢
    exact ⟨Nat.pos_of_dvd_of_pos hd hq.1,(Nat.le_of_dvd hq.1 hd).trans hq.2⟩
  | succ j ih =>
    intro q d hq hd
    rw [scope,levels,mem_union] at hq
    rcases hq with h|h
    · exact step (ih h hd)
    obtain ⟨p,hp',hq'⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq'
    obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime (hp p hp').1).mp hu with rfl|rfl
    · rw [one_mul]
      exact step (ih hr hv)
    exact extend (ih hr hv) hp'

theorem size (N : ℕ) (P : Finset ℕ) (j : ℕ) :
    ((levels N P j).card:ℝ) ≤ root N * (P.card+1:ℝ)^j := by
  induction j with
  | zero =>
    rw [levels,Nat.card_Icc,Nat.add_sub_cancel,pow_zero,mul_one]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  | succ j ih =>
    have hh : (levels N P (j+1)).card ≤ (levels N P j).card + P.card*(levels N P j).card := by
      rw [levels]
      refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
      exact (sum_le_sum (fun _ _ => card_image_le)).trans_eq (by rw [sum_const,smul_eq_mul])
    rw [pow_succ,← mul_assoc]
    apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr hh)
    rw [Nat.cast_add,Nat.cast_mul]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ih (by positivity))

theorem max_level {N : ℕ} {P : Finset ℕ} (hp : band N (L N) P) (hl : 1 ≤ L N)
    (j : ℕ) : ∀ q, scope N P j q → (q:ℝ) ≤ root N*(32*L N)^j := by
  induction j with
  | zero =>
    intro q hq
    rw [scope,levels,mem_Icc] at hq
    rw [pow_zero,mul_one]
    exact (Nat.cast_le.mpr hq.2).trans (Nat.floor_le (Real.sqrt_nonneg _))
  | succ j ih =>
    intro q hq
    rw [scope,levels,mem_union] at hq
    rw [pow_succ,← mul_assoc]
    rcases hq with h|h
    · exact (ih q h).trans (le_mul_of_one_le_right
        ((Nat.cast_nonneg _).trans (ih q h)) (by linarith))
    obtain ⟨p,hp',hq'⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq'
    rw [Nat.cast_mul,mul_comm (p:ℝ)]
    exact mul_le_mul (ih r hr) (hp p hp').2.2.2 (by positivity)
      ((Nat.cast_nonneg _).trans (ih r hr))

end
end Focus
