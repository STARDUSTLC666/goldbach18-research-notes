import GoldbachOrbitSplit

/-!
# Off-diagonal pairs lie on three families of positive shifts
-/

namespace OrbitCount
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSplit
variable {N m : ℕ}

def steps (m N : ℕ) := Icc 1 (2*N/m)

def triples (t x : ℕ) : Finset (ℕ × ℕ) := {(x,x+t),(x,x-t),(x,t-x)}

def reached (t : ℕ) (U V : Finset ℕ) :=
  U.filter fun x => x+t ∈ V ∨ x-t ∈ V ∨ t-x ∈ V

def links (m : ℕ) (U V : Finset ℕ) :=
  (U ×ˢ V).filter fun a => clash m a.2 a.1

def cross (N m : ℕ) (U : Finset ℕ) := links m U (original N)

theorem index {t : ℕ} (ht : 0 < t) (hh : t ≤ 2*N) (he : m ∣ t) :
    ∃ j ∈ steps m N, t = j*m := by
  obtain ⟨j,rfl⟩ := he
  refine ⟨j,mem_Icc.mpr ⟨(Nat.pos_of_mul_pos_left ht),?_⟩,mul_comm _ _⟩
  have hm := Nat.pos_of_mul_pos_right ht
  rw [Nat.le_div_iff_mul_le hm,mul_comm j]
  exact hh

theorem locate {V : Finset ℕ} (hv : ∀ p ∈ V, 0 < p ∧ p < N)
    {p x : ℕ} (hp : p ∈ V) (hx : x < N)
    (h : clash m p x) {U : Finset ℕ} (hu : x ∈ U) :
    ∃ j ∈ steps m N, x ∈ reached (j*m) U V ∧ (x,p) ∈ triples (j*m) x := by
  obtain ⟨hpr,hl⟩ := hv p hp
  rcases h with ⟨hne,h⟩|h
  · rcases lt_or_gt_of_ne hne with he|he
    · obtain ⟨j,hj,ht⟩ := index (N:=N) (Nat.sub_pos_of_lt he) (by omega)
        ((Nat.modEq_iff_dvd' he.le).mp h)
      have hh : x-j*m = p := by omega
      refine ⟨j,hj,mem_filter.mpr ⟨hu,Or.inr (Or.inl (by rwa [hh]))⟩,?_⟩
      simp [triples,hh]
    obtain ⟨j,hj,ht⟩ := index (N:=N) (Nat.sub_pos_of_lt he) (by omega)
      ((Nat.modEq_iff_dvd' he.le).mp h.symm)
    have hh : x+j*m = p := by omega
    refine ⟨j,hj,mem_filter.mpr ⟨hu,Or.inl (by rwa [hh])⟩,?_⟩
    simp [triples,hh]
  obtain ⟨j,hj,ht⟩ := index (N:=N) (by omega : 0 < p+x) (by omega) h
  have hh : j*m-x = p := by omega
  refine ⟨j,hj,mem_filter.mpr ⟨hu,Or.inr (Or.inr (by rwa [hh]))⟩,?_⟩
  simp [triples,hh]

theorem count {U V : Finset ℕ} (hu : ∀ x ∈ U, x < N) (hv : ∀ p ∈ V, 0 < p ∧ p < N) :
    ((links m U V).card:ℝ) ≤ 3 * ∑ j ∈ steps m N, ((reached (j*m) U V).card:ℝ) := by
  let R := fun j => (reached (j*m) U V).biUnion (triples (j*m))
  have hi : links m U V ⊆ (steps m N).biUnion R := by
    rintro ⟨x,p⟩ ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    obtain ⟨hx,hp⟩ := mem_product.mp h₁
    obtain ⟨j,hj,hx',he⟩ := locate hv hp (hu x hx) h₂ hx
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨x,hx',he⟩⟩
  have hh (j : ℕ) : (R j).card ≤ 3 * (reached (j*m) U V).card := by
    have hv (x : ℕ) : (triples (j*m) x).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_singleton _).le _)) _)
    exact card_biUnion_le.trans ((sum_le_sum (fun x _ => hv x)).trans_eq (by
      rw [sum_const,smul_eq_mul,mul_comm]))
  have hb := ((card_le_card hi).trans card_biUnion_le).trans (sum_le_sum fun j _ => hh j)
  rw [← mul_sum] at hb
  exact_mod_cast hb

end
end OrbitCount
