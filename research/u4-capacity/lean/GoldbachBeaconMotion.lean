import GoldbachBeaconDensity

/-!
# All changes of two finite sets controlled by individual character values
-/

namespace BeaconMotion
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconNormal

def distance (D A D' A' : Finset ℕ) : ℕ := (D \ D').card + (A' \ A).card

variable {B : ℝ} {w f : ℂ} {r k : ℕ} {D A D' A' : Finset ℕ}

theorem shorter (hk : k ≤ r) (hw : ‖w‖ ≤ B) (hf : ‖w+r*f‖ ≤ B) :
    ‖w+k*f‖ ≤ B := by
  rcases r.eq_zero_or_pos with h|h
  · have he : k = 0 := by omega
    simpa only [he,Nat.cast_zero,zero_mul,add_zero] using hw
  have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr h)
  calc
    _ = ‖(r:ℂ)*(w+k*f)‖ := by rw [norm_mul,Complex.norm_natCast]
    _ = ‖((↑(r-k):ℂ)*w) + k*(w+r*f)‖ := by rw [Nat.cast_sub hk];ring_nf
    _ ≤ ‖((↑(r-k):ℂ)*w)‖ + ‖(k:ℂ)*(w+r*f)‖ := norm_add_le _ _
    _ ≤ (r-k:ℝ)*B + k*B := by
      rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Nat.cast_sub hk]
      exact add_le_add (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hx))
        (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
    _ = r*B := by ring

theorem average {ι : Type} {P : Finset ι} {u : ι → ℂ} (hp : 0 < P.card)
    (hu : ∀ i ∈ P, ‖w+P.card*u i‖ ≤ B) : ‖w+∑ i ∈ P, u i‖ ≤ B := by
  have hh := (norm_sum_le (s:=P) (f:=fun i => w+P.card*u i)).trans (sum_le_sum hu)
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_add,norm_mul,Complex.norm_natCast] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr hp)

theorem corners {ι : Type} {P M : Finset ι} {u : ι → ℂ}
    (he : P.card = M.card) (hk : P.card ≤ r) (hw : ‖w‖ ≤ B)
    (h : ∀ i j, ‖w+r*(u i-u j)‖ ≤ B) :
    ‖w + (∑ i ∈ P, u i) - (∑ j ∈ M, u j)‖ ≤ B := by
  rcases P.card.eq_zero_or_pos with hp|hp
  · simpa [card_eq_zero.mp hp,card_eq_zero.mp (he.symm.trans hp)] using hw
  rw [sub_eq_add_neg,← sum_neg_distrib]
  refine average (he ▸ hp : 0 < M.card) fun j _ => ?_
  rw [← he,add_right_comm]
  refine average hp fun i _ => ?_
  convert shorter hk hw (h i j) using 2
  ring

theorem edit (he : D.card = A.card) (he' : D'.card = A'.card)
    (hk : distance D A D' A' ≤ r) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hw : ‖test χ A - test χ D‖ ≤ B)
    (h : ∀ i j : ℕ, ‖test χ A - test χ D + r*(χ (i : ZMod q)-χ (j : ZMod q))‖ ≤ B) :
    ‖test χ A' - test χ D'‖ ≤ B := by
  let P := (D \ D').disjSum (A' \ A)
  let M := (D' \ D).disjSum (A \ A')
  let u : ℕ ⊕ ℕ → ℂ := Sum.elim (fun i => χ (i : ZMod q)) (fun i => χ (i : ZMod q))
  have hs : P.card = M.card := by
    simp only [P,M,card_disjSum]
    have h₁ := card_sdiff_add_card_inter D D'
    have h₂ := card_sdiff_add_card_inter D' D
    have h₃ := card_sdiff_add_card_inter A A'
    have h₄ := card_sdiff_add_card_inter A' A
    rw [inter_comm] at h₂ h₄
    omega
  have hu : ∀ i j, ‖test χ A - test χ D + r*(u i-u j)‖ ≤ B := by
    rintro (i|i) (j|j) <;> exact h i j
  have ht := corners hs (by simpa only [P,card_disjSum,distance] using hk) hw hu
  simp only [P,M,sum_disjSum,u,Sum.elim_inl,Sum.elim_inr] at ht
  have sub (S T : Finset ℕ) :
      test χ (S \ T) - test χ (T \ S) = test χ S - test χ T := by
    have h₁ := sum_sdiff (show S ∩ T ⊆ S from inter_subset_left) (f:=fun i : ℕ => χ (i : ZMod q))
    have h₂ := sum_sdiff (show S ∩ T ⊆ T from inter_subset_right) (f:=fun i : ℕ => χ (i : ZMod q))
    rw [show S \ (S ∩ T) = S \ T by ext;simp] at h₁
    rw [show T \ (S ∩ T) = T \ S by ext;simp] at h₂
    unfold test
    rw [← h₁,← h₂]
    ring
  have eq : test χ A' - test χ D' =
      test χ A - test χ D + (test χ (D \ D') + test χ (A' \ A)) -
      (test χ (D' \ D) + test χ (A \ A')) := by
    linear_combination -(sub D D') - (sub A' A)
  rw [eq]
  exact ht

end
end BeaconMotion
