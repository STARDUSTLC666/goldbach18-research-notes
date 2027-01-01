import GoldbachOrbitDiscard

/-!
# Cover the three shifts by two pairs of forbidden residue classes
-/

namespace OrbitFilter
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitCount OrbitDiscard
open MarkedUniform (levelZ)

def residue (t p : ℕ) (b : Bool) :=
  if p = 2 then 0 else if b then p - t % p else t

def avoids (N t x : ℕ) (b : Bool) :=
  ∀ p ∈ (levelZ N).primesLE, ¬ x ≡ 0 [MOD p] ∧ ¬ x ≡ residue t p b [MOD p]

theorem add_root {x p t : ℕ} (hp : 0 < p) (he : x ≡ p-t % p [MOD p]) :
    p ∣ x+t := by
  have h : t ≡ t % p [MOD p] := (Nat.mod_modEq _ _).symm
  have hs := he.add h
  rw [Nat.sub_add_cancel (Nat.mod_lt t hp).le] at hs
  exact Nat.modEq_zero_iff_dvd.mp (hs.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

theorem divides {p t : ℕ} (hp : p.Prime) {b : Bool} (h : 0 ≡ residue t p b [MOD p]) :
    p ∣ 2*t := by
  by_cases he : p=2
  · exact dvd_mul_of_dvd_left (dvd_of_eq he) _
  unfold residue at h
  rw [ite_eq_right he] at h
  apply dvd_mul_of_dvd_right
  cases b
  · exact Nat.modEq_zero_iff_dvd.mp h.symm
  simpa using add_root (x:=0) (t:=t) hp.pos h

def tiny (N t : ℕ) (V : Finset ℕ) :=
  ((dust N V).image (fun p => p-t) ∪ (dust N V).image (fun p => p+t)) ∪
   (dust N V).image (fun p => t-p)

theorem size (N t : ℕ) (V : Finset ℕ) : (tiny N t V).card ≤ 3 * (dust N V).card := by
  unfold tiny
  refine ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) card_image_le)).trans ?_
  omega

theorem original_dust (N : ℕ) : (dust N (original N)).card ≤ levelZ N := by
  have hh : dust N (original N) ⊆ Icc 1 (levelZ N) := by
    intro x hx
    obtain ⟨hx,p,hp,hd⟩ := mem_filter.mp hx
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
    have he := ((mem_filter.mp hx).2.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    exact mem_Icc.mpr ⟨(mem_filter.mp hx).2.pos,he ▸ hl⟩
  simpa using card_le_card hh

theorem cover {N t : ℕ} {U V : Finset ℕ} (hv : ∀ y ∈ V, 0 < y ∧ y < N)
    {x : ℕ} (hx : x ∈ reached t U V)
    (hd : x ∉ dust N U) (he : x ∉ tiny N t V) :
    avoids N t x false ∨ avoids N t x true := by
  obtain ⟨hu,hx⟩ := mem_filter.mp hx
  have h₁ (p : ℕ) (hp : p ∈ (levelZ N).primesLE) : ¬ x ≡ 0 [MOD p] :=
    fun h => clean hu hd p hp (Nat.modEq_zero_iff_dvd.mp h)
  rcases hx with h|h|h
  · have hh : x+t ∉ dust N V := fun hv =>
      he (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x+t,hv,by omega⟩)))
    right
    intro p hp
    refine ⟨h₁ p hp,?_⟩
    by_cases hs : p=2
    · simpa [residue,hs] using h₁ p hp
    simp only [residue,hs,ite_false,ite_true]
    exact fun hm => clean h hh p hp (add_root (Nat.mem_primesLE.mp hp).2.pos hm)
  · have := (hv _ h).1
    have hh : x-t ∉ dust N V := fun hv =>
      he (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x-t,hv,by omega⟩)))
    left
    intro p hp
    refine ⟨h₁ p hp,?_⟩
    by_cases hs : p=2
    · simpa [residue,hs] using h₁ p hp
    simp only [residue,hs,ite_false,Bool.false_eq_true]
    exact fun hm => clean h hh p hp ((Nat.modEq_iff_dvd' (show t ≤ x by omega)).mp hm.symm)
  have := (hv _ h).1
  have hh : t-x ∉ dust N V := fun hv =>
    he (mem_union_right _ (mem_image.mpr ⟨t-x,hv,by omega⟩))
  left
  intro p hp
  refine ⟨h₁ p hp,?_⟩
  by_cases hs : p=2
  · simpa [residue,hs] using h₁ p hp
  simp only [residue,hs,ite_false,Bool.false_eq_true]
  exact fun hm => clean h hh p hp ((Nat.modEq_iff_dvd' (show x ≤ t by omega)).mp hm)

end
end OrbitFilter
