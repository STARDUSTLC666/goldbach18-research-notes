import GoldbachPrismSpectrum
import GoldbachPrismBound

/-!
# Return to the original, untrimmed D and A

A tuple of local nonprincipal characters gives an actual tested character.
This includes the vanishing at a nonunit of the product modulus.
-/

namespace PrismReturn
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismSpectrum PrismScale PrismLift ProfileDivisors

variable {t Q N R : ℕ} {C : ℝ} {A D S U : Finset ℕ}

def lifted {t : ℕ} (w : Words t) : DirichletCharacter ℂ t :=
  ∏ p : t.primeFactors, DirichletCharacter.changeLevel (Nat.dvd_of_mem_primeFactors p.property) (w p).val

theorem agrees (ht : 0 < t) (w : Words t) (x : ℕ) :
    lifted (t:=t) w (x:ZMod t) = phase (t:=t) w x := by
  by_cases hx : x.Coprime t
  · have hu := (ZMod.isUnit_iff_coprime x t).mpr hx
    have he (s : Finset ↥t.primeFactors) :
        (∏ p ∈ s, DirichletCharacter.changeLevel (Nat.dvd_of_mem_primeFactors p.property)
          (w p).val) (x:ZMod t) = ∏ p ∈ s, (w p).val (x:ZMod p.val) := by
      induction s using Finset.induction_on with
      | empty => simp [MulChar.one_apply hu]
      | @insert p s hp ih =>
        have hd := Nat.dvd_of_mem_primeFactors p.property
        have hh : DirichletCharacter.changeLevel hd (w p).val (x:ZMod t) =
            (w p).val (x:ZMod p.val) := by
          simpa using (w p).val.changeLevel_eq_cast_of_dvd' hd (a:=(x:ℤ))
            (Nat.isCoprime_iff_coprime.mpr hx)
        rw [prod_insert hp,prod_insert hp,MulChar.mul_apply,ih,hh]
    exact he univ
  obtain ⟨p,hp,hx',ht'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
  let i : ↥t.primeFactors := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,ht',ht.ne'⟩⟩
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime x t).mp hx)]
  apply Eq.symm
  refine prod_eq_zero (mem_univ i) ?_
  exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime x p).mp
    (fun h => hp.coprime_iff_not_dvd.mp h.symm hx'))

theorem number (ht : Squarefree t) : Fintype.card (Words t) ≤ t := by
  unfold Words
  rw [Fintype.card_pi]
  have he : ∏ p : t.primeFactors, p.val = t := by
    rw [prod_coe_sort t.primeFactors (fun p => p),Nat.prod_primeFactors_of_squarefree ht]
  refine le_trans (b:=∏ p : t.primeFactors, p.val) ?_ he.le
  apply Finset.prod_le_prod
  intro p _
  have h := Nat.prime_of_mem_primeFactors p.property
  have : NeZero p.val := ⟨h.ne_zero⟩
  rw [Fintype.card_coe,menu,dite_eq_right h.ne_zero]
  refine (card_le_univ _).trans ?_
  rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le _

theorem reach (h : Ready C N) : horizon N ≤ cutoff N :=
  Nat.pow_le_pow_right h.pos (by decide)

theorem point (hc : 0 ≤ C) (h : Ready C N) (hs : Shape N D A) (ht : Tests C N D A)
    (hS : S = D ∨ S = A) (hr : t ∈ levels (horizon N)) (w : Words t) :
    ‖∑ n ∈ S, phase (t:=t) w n‖^2 ≤
      2 * ‖∑ n ∈ above N D, phase (t:=t) w n‖^2 + 8 * tolerance C N ^ 2 := by
  obtain ⟨hp,hq⟩ := mem_Icc.mp (mem_filter.mp hr).1
  have : NeZero t := ⟨Nat.ne_of_gt hp⟩
  let χ := lifted (t:=t) w
  have he : (t:ℝ) ≤ sqrt N := (Nat.cast_le.mpr (hq.trans (reach h))).trans h.tests
  have hb : (cutoff N:ℝ) ≤ tolerance C N := h.tests.trans (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_rpow h.log1 hc))
  have hd : (D \ above N D).card ≤ cutoff N := by
    have hi : D \ above N D ⊆ Icc 1 (cutoff N) := by
      intro x hx
      obtain ⟨hx,hv⟩ := Finset.mem_sdiff.mp hx
      exact mem_Icc.mpr ⟨(hs.1 _ hx).1.pos,le_of_not_gt fun hg => hv (mem_filter.mpr ⟨hx,hg⟩)⟩
    exact (card_le_card hi).trans_eq (by simp)
  have hu : ‖test χ D - test χ (above N D)‖ ≤ tolerance C N := by
    have hx : test χ D - test χ (above N D) = test χ (D \ above N D) :=
      sub_eq_iff_eq_add.mpr (sum_sdiff (show above N D ⊆ D from filter_subset _ _)).symm
    rw [hx]
    refine (norm_sum_le _ _).trans ?_
    have hv := sum_le_sum (s:=D \ above N D) (fun n _ => χ.norm_le_one (n:ZMod t))
    rw [sum_const,nsmul_eq_mul,mul_one] at hv
    exact hv.trans ((Nat.cast_le.mpr hd).trans hb)
  have hv : ‖test χ S - test χ D‖ ≤ tolerance C N := by
    rcases hS with rfl | rfl
    · simpa using (Nat.cast_nonneg (α:=ℝ) (cutoff N)).trans hb
    exact ht t χ he
  have hx := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hv hu)
  have hm : ‖test χ S‖ ≤ ‖test χ (above N D)‖ + 2*tolerance C N := by
    linarith only [hx,norm_sub_norm_le (test χ S) (test χ (above N D))]
  have hpos := (Nat.cast_nonneg (α:=ℝ) (cutoff N)).trans hb
  simp_rw [← agrees hp w]
  change ‖test χ S‖^2 ≤ 2*‖test χ (above N D)‖^2 + _
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hm 2,
    sq_nonneg (‖test χ (above N D)‖ - 2*tolerance C N)]

theorem transfer (hc : 0 ≤ C) (h : Ready C N) (hs : Shape N D A) (ht : Tests C N D A)
    (hS : S = D ∨ S = A) :
    PrismSpectrum.power S (horizon N) ≤
      2*PrismSpectrum.power (above N D) (horizon N) + 8*(cutoff N:ℝ)^2*tolerance C N^2 := by
  have hh (t : ℕ) (hr : t ∈ levels (horizon N)) :
      block S t ≤ 2*block (above N D) t + 8*cutoff N*tolerance C N^2 := by
    have he := sum_le_sum (s:=univ) (fun w _ => point hc h hs ht hS hr w)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at he
    refine he.trans (add_le_add le_rfl ?_)
    have hx := (number (mem_filter.mp hr).2).trans
      ((mem_Icc.mp (mem_filter.mp hr).1).2.trans (reach h))
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hx)
      (by positivity : 0 ≤ 8*tolerance C N^2)).trans_eq (by ring)
  have hn : (levels (horizon N)).card ≤ cutoff N :=
    (card_filter_le _ _).trans ((by simp : (Icc 1 (horizon N)).card ≤ horizon N).trans (reach h))
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hn)
    (show 0 ≤ 8*cutoff N*tolerance C N^2 by positivity)
  exact he.trans_eq (by ring)

end
end PrismReturn
