import GoldbachQuotaFinal

/-!
# All tested complex characters and their four signed real projections
-/

namespace PolarFamily
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open RootLengths

def level (q : ℕ) [NeZero q] : Finset (ℕ → ℂ) :=
  (univ : Finset (DirichletCharacter ℂ q)).image (fun χ n => χ (n : ZMod q))

def levels (q : ℕ) : Finset (ℕ → ℂ) :=
  if h : q = 0 then ∅ else @level q ⟨h⟩

def bank (N : ℕ) := (moduli N).biUnion levels

def parts (z : ℕ → ℂ) : Finset (ℕ → ℝ) :=
  {fun n => (z n).re, fun n => -(z n).re, fun n => (z n).im, fun n => -(z n).im}

def probes (N : ℕ) := (bank N).biUnion parts

theorem belongs {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ sqrt N) :
    (fun n : ℕ => χ (n : ZMod q)) ∈ bank N := by
  have hn := NeZero.ne q
  refine mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,Nat.le_floor hq⟩,?_⟩
  rw [levels,dite_eq_right hn]
  exact mem_image.mpr ⟨χ,mem_univ _,rfl⟩

theorem extract {N : ℕ} {z : ℕ → ℂ} (hz : z ∈ bank N) :
    ∃ q ∈ moduli N, ∃ χ : DirichletCharacter ℂ q, (fun n : ℕ => χ (n : ZMod q)) = z := by
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp hz
  have hn : q ≠ 0 := Nat.ne_of_gt (RootLengths.valid hq).1
  rw [levels,dite_eq_right hn] at h
  obtain ⟨χ,_,he⟩ := mem_image.mp h
  exact ⟨q,hq,χ,he⟩

theorem limit {N : ℕ} {f : ℕ → ℝ} (hf : f ∈ probes N) (k : ℕ) : |f k| ≤ 1 := by
  obtain ⟨z,hz,h⟩ := mem_biUnion.mp hf
  obtain ⟨q,hq,χ,rfl⟩ := extract hz
  have : NeZero q := ⟨Nat.ne_of_gt (RootLengths.valid hq).1⟩
  have hr := (Complex.abs_re_le_norm _).trans (χ.norm_le_one (k : ZMod q))
  have hi := (Complex.abs_im_le_norm _).trans (χ.norm_le_one (k : ZMod q))
  simp only [parts,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp only [abs_neg] <;> assumption

theorem small (N : ℕ) : (bank N).card ≤ N := by
  have h (q : ℕ) (hq : q ∈ moduli N) : (levels q).card ≤ ⌊sqrt N⌋₊ := by
    have hn : q ≠ 0 := Nat.ne_of_gt (RootLengths.valid hq).1
    have : NeZero q := ⟨hn⟩
    have he : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [levels,dite_eq_right hn,level]
    refine card_image_le.trans ?_
    rw [card_univ,he]
    exact (Nat.totient_le q).trans (mem_Icc.mp hq).2
  refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
  rw [sum_const,smul_eq_mul,RootLengths.size]
  have hv := mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.floor_le (sqrt_nonneg (N:ℝ)))
  rw [mul_self_sqrt (Nat.cast_nonneg _)] at hv
  exact_mod_cast hv

theorem count (N : ℕ) : (probes N).card ≤ 4 * N := by
  have h (z : ℕ → ℂ) (_ : z ∈ bank N) : (parts z).card ≤ 4 := by
    unfold parts
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) _)) _)
  refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (small N)

end
end PolarFamily
