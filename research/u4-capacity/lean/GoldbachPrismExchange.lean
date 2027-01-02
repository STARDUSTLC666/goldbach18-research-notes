import GoldbachPrismRows

/-!
# Transfer the additive estimates through the original character tests
-/

namespace PrismExchange
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting
open PrismRows PeriodicSieve

variable {C : ℝ} {N Q q : ℕ} {D A U V : Finset ℕ}

theorem point (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) [NeZero q] (hq : (q:ℝ) ≤ sqrt N)
    (u : (ZMod q)ˣ) :
    ‖freq D u - freq A u‖ ≤ 8 * sqrt q * tolerance C N := by
  let f := fun n : ℕ => ZMod.stdAddChar ((u : ZMod q) * (n:ZMod q))
  have h (n m : ℕ) (e : n ≡ m [MOD q]) : f n = f m := by
    unfold f
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr e]
  have hr := RootTransfer.periodic (g:=fun n => (f n).re) (M:=1) hc hl hs ht
    (NeZero.pos q) hq (fun n m e => congrArg Complex.re (h n m e))
    (fun n => (Complex.abs_re_le_norm _).trans_eq (WaveFourier.modulus _))
  have hi := RootTransfer.periodic (g:=fun n => (f n).im) (M:=1) hc hl hs ht
    (NeZero.pos q) hq (fun n m e => congrArg Complex.im (h n m e))
    (fun n => (Complex.abs_im_le_norm _).trans_eq (WaveFourier.modulus _))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |((∑ n ∈ D, f n) - ∑ n ∈ A, f n).re| +
    |((∑ n ∈ D, f n) - ∑ n ∈ A, f n).im| ≤ _
  rw [Complex.sub_re,Complex.re_sum,Complex.re_sum,Complex.sub_im,Complex.im_sum,Complex.im_sum]
  linarith only [hr,hi]

theorem four (x y u v : ℂ) :
    ‖x‖^2 ≤ 4*(‖y‖^2+‖u‖^2+‖v‖^2+‖(x+v)-(y+u)‖^2) := by
  let a := (x+v)-(y+u)
  have h : ‖x‖ ≤ ‖y‖+‖u‖+‖v‖+‖a‖ := by
    have he : x = (y+u-v)+a := by unfold a;ring
    conv_lhs => rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  change _ ≤ 4*(‖y‖^2+‖u‖^2+‖v‖^2+‖a‖^2)
  nlinarith only [sq_nonneg (‖y‖-‖u‖),sq_nonneg (‖v‖-‖a‖),
    sq_nonneg (‖y‖+‖u‖-‖v‖-‖a‖)]

theorem single (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hu : U ⊆ A) (hv : V ⊆ D)
    [NeZero q] (hq : (q:ℝ) ≤ sqrt N) :
    energy V q ≤ 4*(energy U q + energy (A \ U) q + energy (D \ V) q) +
      256*(q:ℝ)^2*(tolerance C N)^2 := by
  have h (i : (ZMod q)ˣ) (_ : i ∈ univ) : ‖freq V i‖^2 ≤
      4*(‖freq U i‖^2 + ‖freq (A \ U) i‖^2 + ‖freq (D \ V) i‖^2) +
        256*q*(tolerance C N)^2 := by
    have he := four (freq V i) (freq U i) (freq (A \ U) i) (freq (D \ V) i)
    have e (S W : Finset ℕ) (hw : W ⊆ S) :
        freq W i + freq (S \ W) i = freq S i := by rw [add_comm];exact sum_sdiff hw
    rw [e _ _ hv,e _ _ hu] at he
    have hp := pow_le_pow_left₀ (norm_nonneg _) (point hc hl hs ht hq i) 2
    rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hp
    linarith only [hp,he]
  simp only [formula]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      card_univ,ZMod.card_units_eq_totient]
  have hh : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  linarith only [mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ 256*q*(tolerance C N)^2)]

theorem transfer (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hu : U ⊆ A) (hv : V ⊆ D)
    (hQ : (Q:ℝ) ≤ sqrt N) :
    PrismRows.total Q V ≤ 4*(PrismRows.total Q U + PrismRows.total Q (A \ U) +
      PrismRows.total Q (D \ V)) + 256*(Q:ℝ)^3*(tolerance C N)^2 := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) : energy V q ≤
      4*(energy U q + energy (A \ U) q + energy (D \ V) q) +
        256*(Q:ℝ)^2*(tolerance C N)^2 := by
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    have hv' : (q:ℝ) ≤ Q := Nat.cast_le.mpr (mem_Icc.mp hq).2
    refine (single hc hl hs ht hu hv (hv'.trans hQ)).trans ?_
    gcongr
  unfold PrismRows.total
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel]
  ring

end
end PrismExchange
