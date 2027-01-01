import GoldbachArcRoots

/-!
# A single signed offset costs one sieve row
-/

namespace ArcRow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcRoots FreeSieve FreeMain MaskCapacity ClassParameters

def res (m : ℕ) (b : ℤ) := (b:ZMod m).val

def row (m : ℕ) (X U : Finset ℕ) (d : Bool) (b : ℤ) :=
  (X ×ˢ U).filter fun z => (z.2:ℤ) = m*orient d z.1 + b

theorem lift {m : ℕ} (hm : 1 ≤ m) (b : ℤ) :
    ∃ a : ℤ, (res m b:ℤ)-m*a = b := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hd : (m:ℤ) ∣ (res m b:ℤ)-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
      res,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨a,ha⟩ := hd
  exact ⟨a,by omega⟩

theorem project {m N : ℕ} {X U : Finset ℕ} {d : Bool} {a b : ℤ}
    (hm : 1 ≤ m) (hp : ∃ j : ℕ, m = 2^j)
    (ha : (res m b:ℤ)-m*a = b) (hx' : ∀ x ∈ X, rough N x) (hu : ∀ x ∈ U, rough N x) :
    (row m X U d b).card ≤ (cell N m U (res m b) (rules m (res m b) a)).card := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change (y:ℤ) = m*orient d x+b at he
    have hz := congrArg (fun z : ℤ => (z:ZMod m)) he
    simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,zero_mul,zero_add] at hz
    have hr : y % m = res m b := by
      rw [res,← hz,ZMod.val_natCast]
    have hi := Nat.mod_add_div y m
    rw [hr] at hi
    have hs : orient d x = (y/m:ℕ) + a := by
      have hmi : (0:ℤ) < m := by exact_mod_cast hm
      have hh : (res m b:ℤ) + m*((y/m:ℕ):ℤ) = y := by exact_mod_cast hi
      apply mul_left_cancel₀ hmi.ne'
      linarith only [hh,he,ha]
    exact mem_filter.mpr ⟨hy,hr,pass hp (hx' x hx) (hu y hy) hs hi.symm⟩
  rintro ⟨x,y⟩ h ⟨u,v⟩ k hv
  change y = v at hv
  subst v
  have he : (y:ℤ) = m*orient d x + b := (mem_filter.mp h).2
  have hf : (y:ℤ) = m*orient d u + b := (mem_filter.mp k).2
  have hmi : (0:ℤ) < m := by exact_mod_cast hm
  have hx : orient d x = orient d u := mul_left_cancel₀ hmi.ne' (add_right_cancel (he.symm.trans hf))
  refine Prod.ext ?_ rfl
  cases d <;> simpa [orient] using hx

theorem bound {C : ℝ} (hc : 0 ≤ C) {N m t : ℕ} {X U : Finset ℕ} {d : Bool} {e : ℕ → ℝ}
    (hl : 1 ≤ log N) (hm : 1 ≤ m) (hp : ∃ j : ℕ, m = 2^j)
    (hx : ∀ x ∈ X, rough N x) (hu : ∀ x ∈ U, rough N x) (hw : envelope C N m U e)
    {b : ℤ} (ht : 1 ≤ t) (hb : b.natAbs = t) :
    ((row m X U d b).card:ℝ) ≤ (2*coeff C*base N/m)*P t + e (res m b) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨a,ha⟩ := lift hm b
  have hr : res m b ∈ range m := mem_range.mpr (ZMod.val_lt _)
  refine (Nat.cast_le.mpr (project (d:=d) hm hp ha hx hu)).trans ((hw.2.2 _ hr _).trans ?_)
  apply add_le_add_left
  unfold charge
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ArcRoots.cost hp ha ht hb N)
    (mul_nonneg (coeff_pos hc).le (base_nonneg hl))) (Nat.cast_nonneg _)).trans_eq ?_
  ring

end
end ArcRow
