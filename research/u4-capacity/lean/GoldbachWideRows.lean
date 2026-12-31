import GoldbachCleanRows

/-!
# Arbitrary logarithmic saving in the simultaneous row exceptions

Keep the original tests at exponent C. Increase only the width of the reference
strip, so that the Cauchy inequality retains an additional logarithmic saving.
-/

namespace WideRows
open Finset Filter Real SemiprimeReduction CharacterTransfer DivisorMoments
  SwapAveraging PairedAsymptotic ReflectedCounts ProfileDivisors FractionalCover
open scoped Classical
noncomputable section

def wider (C : ℝ) (k : ℕ) := C + k + k

theorem lower_eq {N : ℕ} (hl : 1 ≤ Real.log N) (C : ℝ) (k : ℕ) :
    lower (wider C k) N = lower C N / ((Real.log N)^k)^2 := by
  have hp := zero_lt_one.trans_le hl
  unfold wider lower smoothScale
  rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_natCast]
  ring

theorem rescale {C : ℝ} {N : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ Real.log N)
    (hn : (1:ℝ) ≤ N) (k : ℕ) :
    lower (wider C k) N * (tolerance C N + 1) ≤
       2 * N / (Real.log N)^4 / (Real.log N)^k := by
  have hp := zero_lt_one.trans_le hl
  have hh := one_le_pow₀ (n:=k) hl
  rw [lower_eq hl,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (price hc hl hn).2 (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ hh (by decide)))

theorem rescale_tail {C : ℝ} {N : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ Real.log N)
    (hn : (1:ℝ) ≤ N) (k : ℕ) {S : ℝ} (hs : S ≤ (N:ℝ)*(Real.log N)^256) :
    Real.sqrt (lower (wider C k+260) N * (tolerance C N + 1) * S) ≤
       2 * N / (Real.log N)^4 / (Real.log N)^k := by
  have hp := zero_lt_one.trans_le hl
  rw [show wider C k + 260 = wider (C+260) k by unfold wider; ring,lower_eq hl,
    div_mul_eq_mul_div,div_mul_eq_mul_div,Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  exact div_le_div_of_nonneg_right (tail_cost hc hl hn hs) (by positivity)

theorem improved {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∑ m ∈ Icc 1 (limit (wider C k) N), error (wider C k) N D A m ≤ 4 * N / (Real.log N)^4 / (Real.log N)^k := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [scale_bound (wider C k+260),eventually_ge_atTop 1,
    hg.eventually (eventually_ge_atTop 2)] with N hb hn hl
  intro D A hs ht
  change 2 ≤ Real.log N at hl
  have hlog : 1 ≤ Real.log N := by linarith
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hl' : 0 < Real.log N := by linarith
  have hw : 0 ≤ wider C k := by unfold wider; positivity
  have hy : 0 ≤ lower (wider C k) N := by unfold lower smoothScale; positivity
  have h₁ := (price hw hlog hn').1
  have h₂ := rescale hC hlog hn' k
  have hlim : (limit (wider C k) N:ℝ) ≤ lower (wider C k) N := Nat.floor_le hy
  let V := A \ strip (wider C k) N A
  have hv (a : ℕ) (ha : a ∈ V) : a < N := (hs.2.1 a (mem_sdiff.mp ha).1).2.1
  have he (m : ℕ) (hm : m ∈ Icc 1 (limit (wider C k) N)) :
      error (wider C k) N D A m ≤ (tolerance C N + 1) + size N m V := by
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    have hm' := (Nat.cast_le (α:=ℝ) |>.mpr hm₂).trans (hlim.trans h₁)
    have hd := discrepancy hs ht hm₁ hm' (Nat.mod_lt N hm₁)
    have hsub : atMod N m (strip (wider C k) N A) ⊆ atMod N m A := by
      intro a ha
      obtain ⟨ha',ha''⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_core.mp ha').1,ha''⟩
    have hV : atMod N m V = atMod N m A \ atMod N m (strip (wider C k) N A) := by
      ext x
      simp only [V,atMod,fiber,mem_filter,Finset.mem_sdiff]
      tauto
    have hid : size N m V + size N m (strip (wider C k) N A) = size N m A := by
      unfold size
      rw [hV,← Nat.cast_add,card_sdiff_add_card_eq_card hsub]
    have hv' : 0 ≤ size N m V := Nat.cast_nonneg _
    change |size N m D - size N m A| ≤ _ at hd
    unfold error
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hd).1],by linarith [(abs_le.mp hd).2]⟩
  have h₃ := (price (show 0 ≤ wider C k + 260 by positivity) hlog hn').1
  have hsize : (V.card:ℝ) ≤ lower (wider C k+260) N * (tolerance C N + 1) :=
    WeightedCore.outside hs ht h₃ hlog hb
  have hout : (∑ a ∈ V, tau (N-a)) ≤ 2 * N / (Real.log N)^4 / (Real.log N)^k := by
    apply le_trans _ (rescale_tail hC hlog hn' k (divisor_moment hn hl hv))
    have hh := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (fun a => tau (N-a))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    exact Real.le_sqrt_of_sq_le (hh.trans
      (mul_le_mul_of_nonneg_right hsize (sum_nonneg (fun _ _ => sq_nonneg _))))
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hf := (mul_le_mul_of_nonneg_right hlim
    (show 0 ≤ tolerance C N + 1 by unfold tolerance; positivity)).trans h₂
  exact (add_le_add hf ((divisor_sum (limit (wider C k) N) hv).trans hout)).trans_eq (by ring)

theorem clean {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      let V := CleanRows.keep (wider C k) N D A
      (((D ∪ A) \ V).card:ℝ) ≤ CleanRows.loss N / (Real.log N)^k ∧
      ∀ m ∈ rows N, (m.totient:ℝ) * size N m V ≤
        CleanRows.constant (wider C k) * CleanRows.volume N := by
  have hw : 0 ≤ wider C k := by unfold wider; positivity
  filter_upwards [improved hc k,CleanRows.uniform hw,ProfileSquares.asymptotics,
    scale_bound (wider C k)] with N ht hu hn hb
  intro he D A hs htests
  have hl := (positives hn.2.2.1).1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hl
  have hr : level N ≤ limit (wider C k) N := Nat.le_floor
    ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans (wide_cut hw hn.2.1 (level_power hn.1) hb))
  have hh : Tests (wider C k) N D A := by
    intro q _ χ hq
    exact (htests q χ hq).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn.2.1
        (show C ≤ wider C k by unfold wider; linarith [Nat.cast_nonneg (α:=ℝ) k])) (Real.sqrt_nonneg _))
  exact ⟨(CleanRows.coverage hs hl hr (ht D A hs htests)).trans_eq
    (by unfold CleanRows.loss; ring),(hu he D A hs hh).2⟩

end
end WideRows
