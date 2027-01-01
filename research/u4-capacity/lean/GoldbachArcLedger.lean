import GoldbachArcRow

/-!
# Both signs draw from the same error bound on residue classes
-/

namespace ArcLedger
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcRow OrbitCount FreeSieve FreeMain

def offset (s : Bool) (q k : ℕ) : ℤ :=
  if s then -((k*q:ℕ):ℤ) else ((k*q:ℕ):ℤ)

theorem magnitude (s : Bool) (q k : ℕ) : (offset s q k).natAbs = k*q := by
  cases s <;> simp [offset,Int.natAbs_mul]

theorem signed {m q k j : ℕ} (hm : 1 ≤ m) (hc : m.Coprime q) (s : Bool)
    (h : res m (offset s q k) = res m (offset s q j)) : k % m = j % m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hh := congrArg (fun a : ℕ => (a:ZMod m)) h
  simp only [res,ZMod.natCast_zmod_val] at hh
  have he : ((k*q:ℕ):ZMod m) = ((j*q:ℕ):ZMod m) := by
    cases s <;> simpa [offset] using hh
  exact Nat.ModEq.cancel_right_of_coprime hc ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)

theorem sum_errors {H m q : ℕ} (hm : 1 ≤ m) (hc : m.Coprime q)
    (s : Bool) {e : ℕ → ℝ} (he : ∀ r, 0 ≤ e r) :
    (∑ k ∈ Icc 1 H, e (res m (offset s q k))) ≤
      ((H/m:ℕ)+1:ℝ) * ∑ r ∈ range m, e r := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let f := fun k : ℕ => (k/m,res m (offset s q k))
  have hf : Set.InjOn f (Icc 1 H) := by
    intro k _ j _ h
    have h₁ : k/m = j/m := congrArg Prod.fst h
    have h₂ := signed hm hc s (k:=k) (j:=j) (congrArg Prod.snd h)
    rw [← Nat.mod_add_div k m,h₁,h₂,Nat.mod_add_div]
  have hs : (Icc 1 H).image f ⊆ range (H/m+1) ×ˢ range m := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp hk).2)),mem_range.mpr (ZMod.val_lt _)⟩
  have ha := sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ × ℕ => e z.2) hs
    (fun r _ _ => he _)
  rw [sum_image hf,sum_product] at ha
  simp only [f,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ha
  exact ha

theorem multiplicity {N m q : ℕ} (hm : 1 ≤ m) (hl : q ≤ N) :
    (q.totient:ℝ) * ((((2*(m*N)/q)/m:ℕ):ℝ)+1) ≤ 3*N := by
  have h : q*((2*(m*N)/q)/m) ≤ 2*N := by
    apply le_of_mul_le_mul_right _ hm
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans ?_
    exact (Nat.mul_div_le _ _).trans_eq (by ring)
  have hh : q.totient * ((2*(m*N)/q)/m+1) ≤ 3*N := by
    refine (Nat.mul_le_mul_right _ (Nat.totient_le _)).trans ?_
    rw [mul_add,mul_one]
    omega
  exact_mod_cast hh

end
end ArcLedger
