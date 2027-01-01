import GoldbachArcRow

/-!
# Lifting a congruence to one of the two signed offsets
-/

namespace ArcMatch
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcRow ArcRoots OrbitCount
open MarkedUniform (levelZ)

def relation (d : Bool) (m q x y : ℕ) :=
  if d then q ∣ m*x+y else m*x ≡ y [MOD q]

def pairs (m q : ℕ) (U V : Finset ℕ) (d : Bool := false) :=
  (U ×ˢ V).filter fun a => relation d m q a.1 a.2

theorem position {N m x y : ℕ} (hm : 1 ≤ m) (hx : x < N) (hy : y < N) :
    m*x + y ≤ 2*(m*N) := by
  have hi := Nat.mul_le_mul_left m hx.le
  have hj : N ≤ m*N := Nat.le_mul_of_pos_left N hm
  omega

theorem locate {N m q : ℕ} (hm : 1 ≤ m) (he : 2 ∣ m)
    (hz : 2 ≤ levelZ N) {X U : Finset ℕ} (hv : ∀ x ∈ X, x < N) (hu : ∀ y ∈ U, y < N)
    (hr : ∀ y ∈ U, rough N y) {x y : ℕ} {d : Bool} (h : (x,y) ∈ pairs m q X U d) :
    ∃ k ∈ steps q (m*N), (x,y) ∈ row m X U d ((k*q:ℕ):ℤ) ∨
      (x,y) ∈ row m X U d (-((k*q:ℕ):ℤ)) := by
  obtain ⟨ha,hc⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp ha
  have hh := position hm (hv x hx) (hu y hy)
  by_cases hd : d = true
  · subst d
    change q ∣ m*x+y at hc
    have hny : 0 < y := Nat.pos_of_ne_zero fun h₀ => hr y hy 2
      (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩) (by rw [h₀];exact dvd_zero _)
    obtain ⟨k,hk,hk'⟩ := OrbitCount.index (N:=m*N) (by omega : 0 < m*x+y) hh hc
    refine ⟨k,hk,Or.inl (mem_filter.mpr ⟨ha,?_⟩)⟩
    change (y:ℤ) = m*(-(x:ℤ)) + ((k*q:ℕ):ℤ)
    have hi : (m:ℤ)*x+y = ((k*q:ℕ):ℤ) := by exact_mod_cast hk'
    rw [mul_neg]
    omega
  have hf : d = false := by simpa using hd
  subst d
  change m*x ≡ y [MOD q] at hc
  have hn : m*x ≠ y := by
    intro h'
    exact hr y hy 2 (Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩)
      (h' ▸ dvd_mul_of_dvd_left he x)
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨k,hk,hk'⟩ := OrbitCount.index (N:=m*N) (Nat.sub_pos_of_lt hl) (by omega)
      ((Nat.modEq_iff_dvd' hl.le).mp hc)
    refine ⟨k,hk,Or.inl (mem_filter.mpr ⟨ha,?_⟩)⟩
    change (y:ℤ) = m*x + ((k*q:ℕ):ℤ)
    exact_mod_cast (by omega : y = m*x + k*q)
  obtain ⟨k,hk,hk'⟩ := OrbitCount.index (N:=m*N) (Nat.sub_pos_of_lt hl) (by omega)
    ((Nat.modEq_iff_dvd' hl.le).mp hc.symm)
  refine ⟨k,hk,Or.inr (mem_filter.mpr ⟨ha,?_⟩)⟩
  change (y:ℤ) = m*x + -((k*q:ℕ):ℤ)
  have hh' : (m:ℤ)*x = y + ((k*q:ℕ):ℤ) := by exact_mod_cast (by omega : m*x = y+k*q)
  omega

end
end ArcMatch
