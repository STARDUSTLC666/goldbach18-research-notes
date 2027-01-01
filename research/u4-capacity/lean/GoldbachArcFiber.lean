import GoldbachArcMatch

/-!
# A pair with an exceptional coordinate costs at most one residue class
-/

namespace ArcFiber
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcMatch
variable {m q N : ℕ} {U V : Finset ℕ}

theorem equal {x y q : ℕ} (hd : x/q = y/q) (hr : x ≡ y [MOD q]) : x = y := by
  change x % q = y % q at hr
  rw [← Nat.mod_add_div x q,hd,hr,Nat.mod_add_div]

theorem same_y {x y z : ℕ} {d : Bool} (h : relation d m q x y) (k : relation d m q x z) :
    y ≡ z [MOD q] := by
  cases d
  · exact (show m*x ≡ y [MOD q] from h).symm.trans k
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (m*x))
    ((Nat.modEq_zero_iff_dvd.mpr (show q ∣ m*x+y from h)).trans (Nat.modEq_zero_iff_dvd.mpr k).symm)

theorem same_x {x y z : ℕ} {d : Bool} (h : relation d m q x z) (k : relation d m q y z) :
    m*x ≡ m*y [MOD q] := by
  cases d
  · exact (show m*x ≡ z [MOD q] from h).trans (show m*y ≡ z [MOD q] from k).symm
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl z)
    ((Nat.modEq_zero_iff_dvd.mpr (show q ∣ m*x+z from h)).trans (Nat.modEq_zero_iff_dvd.mpr k).symm)

theorem left (d : Bool) (m q : ℕ) (U : Finset ℕ) (hv : ∀ y ∈ V, y < N) :
    (pairs m q U V d).card ≤ U.card * (N/q+1) := by
  rw [← card_range (N/q+1),← card_product]
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1,z.2/q))
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨hx,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hv _ hy).le))⟩
  intro z hz t ht h
  have h₁ : z.1 = t.1 := (Prod.mk.inj h).1
  have h₂ : z.2/q = t.2/q := (Prod.mk.inj h).2
  have he := (mem_filter.mp hz).2
  rw [h₁] at he
  exact Prod.ext h₁ (equal h₂ (same_y he (mem_filter.mp ht).2))

theorem right (d : Bool) (hc : q.Coprime m) (V : Finset ℕ) (hu : ∀ x ∈ U, x < N) :
    (pairs m q U V d).card ≤ V.card * (N/q+1) := by
  rw [← card_range (N/q+1),← card_product]
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.2,z.1/q))
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨hy,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hu _ hx).le))⟩
  intro z hz t ht h
  have h₁ : z.2 = t.2 := (Prod.mk.inj h).1
  have h₂ : z.1/q = t.1/q := (Prod.mk.inj h).2
  have he := (mem_filter.mp hz).2
  rw [h₁] at he
  exact Prod.ext (equal h₂ (Nat.ModEq.cancel_left_of_coprime hc
    (same_x he (mem_filter.mp ht).2))) h₁

theorem price (hq : q ≤ N) :
    (q.totient:ℝ) * (((N/q:ℕ):ℝ)+1) ≤ 2*N := by
  have hx : q.totient * (N/q+1) ≤ 2*N := by
    refine (Nat.mul_le_mul_right _ (Nat.totient_le _)).trans ?_
    rw [mul_add,mul_one]
    have := Nat.mul_div_le N q
    omega
  exact_mod_cast hx

theorem exceptions {X : Finset ℕ} (d : Bool) (hv : ∀ x ∈ X, x < N)
    (hq : q ≤ N) (hc : q.Coprime m) (hu : ∀ x ∈ U, x < N)
    (V : Finset ℕ) :
    (q.totient:ℝ) * (pairs m q X U d).card ≤
      q.totient * ((pairs m q (X \ V) (U \ V) d).card:ℝ) + 4*N*(V.card:ℝ) := by
  have hi : pairs m q X U d ⊆ pairs m q (X \ V) (U \ V) d ∪
      (pairs m q V U d ∪ pairs m q X V d) := by
    intro z hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    by_cases h : z.1 ∈ V
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h,hy⟩,he⟩))
    by_cases k : z.2 ∈ V
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,k⟩,he⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_sdiff.mpr ⟨hx,h⟩,mem_sdiff.mpr ⟨hy,k⟩⟩,he⟩)
  have ht := (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (left d m q V hu) (right d hc V hv))) _))
  have hb := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hb
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (price hq) (Nat.cast_nonneg (α:=ℝ) V.card)]

end
end ArcFiber
