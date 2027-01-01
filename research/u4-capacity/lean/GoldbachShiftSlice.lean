import GoldbachShiftPlenty

/-!
# Counting displacements that work for many of the same cells
-/

namespace ShiftSlice
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftPlenty RootPacking RootLengths MaskCapacity

def frac (N : ℕ) := log (log N) / (log N)^3
def slice (N : ℕ) (U D : Finset ℕ) (u : ℕ) := U.filter fun x => usable N D x u

variable {N q : ℕ} {D U : Finset ℕ}

theorem eq_base (N : ℕ) : base N = N * frac N := by unfold base frac;ring

theorem nonneg {N : ℕ} (hl : 1 ≤ log N) : 0 ≤ frac N :=
  div_nonneg (log_nonneg hl) (pow_nonneg (log_natCast_nonneg _) _)

theorem transposed (M U D : Finset ℕ) (N : ℕ) :
    ∑ u ∈ M, ((slice N U D u).card:ℝ) =
      ∑ a ∈ U, ((M.filter (usable N D a)).card:ℝ) := by
  simp only [slice,card_filter,Nat.cast_sum]
  rw [sum_comm]

theorem average (hl : (q:ℝ) ≤ sqrt N) (hn : 0 < N)
    (hb : 2*sqrt N ≤ base N)
    (hd : ∀ d ∈ D, d < N) (hu : ∀ x ∈ U, x < N)
    (h : ∀ a ∈ U, rich N q D a) (avoid : ℕ)
    {R : ℝ} (hr : 0 ≤ R) (hu' : 3*R < (U.card:ℝ)) :
    ∃ u ∈ moves N q, u ≠ avoid ∧ R*frac N < ((slice N U D u).card:ℝ) := by
  let M := (moves N q).erase avoid
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hg : 0 < base N := lt_of_lt_of_le (by positivity) hb
  have hs : (M.card:ℝ) * q ≤ 3*N := by
    have hm : M ⊆ moves N q := erase_subset _ _
    have hl' : q ≤ N := Nat.cast_le.mp (hl.trans (by
      have hi : (1:ℝ) ≤ N := by exact_mod_cast hn
      exact sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩))
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hm))
      (Nat.cast_nonneg _)).trans (ShiftCode.size hl')
  have ha (a : ℕ) (ha : a ∈ U) :
      base N ≤ ((M.filter (usable N D a)).card:ℝ) * q := by
    have hw : (moves N q).filter (usable N D a) ⊆ insert avoid (M.filter (usable N D a)) := by
      intro u hu
      obtain ⟨hi,he⟩ := mem_filter.mp hu
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hn =>
        mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hi⟩,he⟩)
    have hi := Nat.cast_le (α:=ℝ) |>.mpr ((choices hd (hu a ha) q).trans
      ((card_le_card hw).trans (card_insert_le _ _)))
    rw [Nat.cast_add,Nat.cast_one] at hi
    have hr' := h a ha
    unfold rich at hr'
    linarith only [hl,hb,hr',mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) q)]
  have he := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul,← sum_mul,← transposed] at he
  have hx : ∑ _u ∈ M, R*frac N < ∑ u ∈ M, ((slice N U D u).card:ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) q)
    have hpos : 0 ≤ frac N := (pos_of_mul_pos_right (by rwa [← eq_base] : 0 < N * frac N) hp.le).le
    refine lt_of_lt_of_le ?_ he
    have hh := mul_lt_mul_of_pos_right hu' hg
    rw [eq_base] at hh
    rw [eq_base]
    linarith only [hh,mul_le_mul_of_nonneg_right hs (mul_nonneg hr hpos)]
  obtain ⟨u,hu,hx⟩ := exists_lt_of_sum_lt hx
  exact ⟨u,(mem_erase.mp hu).2,(mem_erase.mp hu).1,hx⟩

def mass (N : ℕ) := base N * frac N * frac N

theorem two {p : ℕ} {E : Finset ℕ}
    (hp : p ∈ moduli N) (hq : q ∈ moduli N) (hn : 0 < N)
    (ht : error N ≤ base N ∧ 2 * sqrt N ≤ base N)
    (hr : room N p U D) (hs : room N q U E)
    (hd : ∀ d ∈ D, d < N) (he : ∀ e ∈ E, e < N) (hu : ∀ x ∈ U, x < N)
    (h : 15*base N < (U.card:ℝ)) :
    ∃ u ∈ moves N p, ∃ v ∈ moves N q, v ≠ u ∧
      ∃ W ⊆ U, mass N < (W.card:ℝ) ∧ ∀ x ∈ W, usable N D x u ∧ usable N E x v := by
  have hpos : (0:ℝ) < N := by exact_mod_cast hn
  have hl : 0 < base N := lt_of_lt_of_le (by positivity) ht.2
  have hf : 0 < frac N := pos_of_mul_pos_right (by rwa [← eq_base] : 0 < N * frac N)
    (Nat.cast_nonneg _)
  obtain ⟨hp',hp''⟩ := RootLengths.valid hp
  obtain ⟨hq',hq''⟩ := RootLengths.valid hq
  obtain ⟨V,hV,hc,ha⟩ := joint hp' hq' ht.1 hr hs h
  obtain ⟨u,hu',_,hb⟩ := average hp'' hn ht.2 hd (fun x hx => hu x (hV hx))
    (fun x hx => (ha x hx).1) N (R:=3*base N) (by positivity) (by linarith only [hc])
  have hi : slice N V D u ⊆ V := filter_subset _ _
  obtain ⟨v,hv,hn',hk⟩ := average hq'' hn ht.2 he
    (fun x hx => hu x (hV (hi hx))) (fun x hx => (ha x (hi hx)).2) u
    (R:=base N * frac N) (by positivity) (by linarith only [hb])
  exact ⟨u,hu',v,hv,hn',_,(filter_subset _ _).trans (hi.trans hV),hk,
    fun _ hx => ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩⟩

end
end ShiftSlice
