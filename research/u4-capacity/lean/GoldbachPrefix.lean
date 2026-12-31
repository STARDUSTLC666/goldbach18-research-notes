import GoldbachFamily

/-!
# A small divisor recording the first distinct primes of any positive complement

The number of omitted primes controls their least size. This supplies a lower
bound for the logarithm of the retained product, even at the floor cutoff.
-/

namespace PrimePrefix
open Filter Finset Real PrimeFamilies TruncatedProducts ProfileDivisors
open scoped Classical
noncomputable section

def prefixes (F : Finset ℕ) (X : ℕ) :=
  F.powerset.filter fun T => value T ≤ X ∧ ∀ p ∈ T, ∀ q ∈ F \ T, p ≤ q

theorem cut (F : Finset ℕ) {X : ℕ} (hx : 1 ≤ X) :
    ∃ T ⊆ F, value T ≤ X ∧ (∀ p ∈ T, ∀ q ∈ F \ T, p ≤ q) ∧
      ((F \ T).Nonempty → ∃ q ∈ F \ T, X < q * value T ∧ ∀ r ∈ F \ T, q ≤ r) := by
  have h₀ : ∅ ∈ prefixes F X := by simp [prefixes,value,hx]
  obtain ⟨T,hT,hmax⟩ := exists_max_image _ Finset.card ⟨∅,h₀⟩
  obtain ⟨hsub,hle,hord⟩ := mem_filter.mp hT
  have htf := mem_powerset.mp hsub
  refine ⟨T,htf,hle,hord,fun h => ?_⟩
  let q := (F \ T).min' h
  have hm : q ∈ F \ T := min'_mem _ _
  have hmin : ∀ r ∈ F \ T, q ≤ r := fun r hr => min'_le _ r hr
  obtain ⟨hq,hne⟩ := Finset.mem_sdiff.mp hm
  refine ⟨q,hm,lt_of_not_ge fun hle' => ?_,hmin⟩
  have hi : insert q T ∈ prefixes F X := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hq htf),?_,?_⟩
    · rwa [value,prod_insert hne]
    intro p hp r hr
    have hr' := Finset.mem_sdiff.mp hr
    have hr₀ : r ∈ F \ T := Finset.mem_sdiff.mpr
      ⟨hr'.1,fun ht => hr'.2 (mem_insert_of_mem ht)⟩
    rcases mem_insert.mp hp with rfl|hp
    · exact hmin r hr₀
    exact hord p hp r hr₀
  have hc := hmax _ hi
  rw [card_insert_of_notMem hne] at hc
  omega

theorem log_bound {F : Finset ℕ} (hg : good F) {N : ℕ} (hf : value F ≤ N)
    (q : ℕ) (h : ∀ r ∈ F, q ≤ r) : F.card * Real.log q ≤ Real.log N := by
  have hn : 0 < (value F : ℝ) := by exact_mod_cast hg.pos
  have h₁ := Real.log_le_log hn (Nat.cast_le.mpr hf)
  rw [log_value hg] at h₁
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun r hr => ?_) h₁
  by_cases hq : q = 0
  · simp only [hq,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg _
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (h _ hr))

def short (N : ℕ) := ⌊exp (log N / 32)⌋₊

theorem short_le (N : ℕ) : short N ≤ level N :=
  Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [Real.log_natCast_nonneg N] : log N / 32 ≤ log N / 16))

theorem short_square (N : ℕ) : short N * short N ≤ level N := by
  have h : (short N:ℝ) ≤ exp (log N / 32) := Nat.floor_le (exp_pos _).le
  apply Nat.le_floor
  rw [Nat.cast_mul,show log N / 16 = log N / 32 + log N / 32 by ring,Real.exp_add]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) h

theorem select {N x : ℕ} (hx : 0 < x) (hx' : x ≤ N) (_hl : 1 ≤ level N) :
    ∃ T ⊆ x.primeFactors, value T ≤ short N ∧
    let j := (x.primeFactors \ T).card
    j ∈ range (N+2) ∧ (∀ p ∈ T, j * Real.log p ≤ Real.log N) ∧
      (j:ℝ) * (Real.log N / 32) ≤ j * Real.log (value T) + Real.log N := by
  obtain ⟨T,ht,hle,hord,hbig⟩ := cut x.primeFactors (show 1 ≤ short N by
    apply Nat.le_floor; rw [Nat.cast_one,Real.one_le_exp_iff]; exact div_nonneg (Real.log_natCast_nonneg _) (by norm_num))
  let R := x.primeFactors \ T
  have hr : R ⊆ x.primeFactors := sdiff_subset
  have hd : value R ≤ N :=
    (Nat.le_of_dvd hx ((value_dvd hr).trans (Nat.prod_primeFactors_dvd _))).trans hx'
  have hg := (good.factors x).sub hr
  have hsub : R ⊆ range (N+1) := fun _ h => mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors (hr h)).trans hx'))
  have hc := card_le_card hsub
  rw [card_range] at hc
  refine ⟨T,ht,hle,mem_range.mpr (Nat.lt_succ_of_le hc),
    fun p hp => log_bound hg hd p (hord p hp),?_⟩
  change (R.card:ℝ) * _ ≤ R.card * _ + _
  rcases R.eq_empty_or_nonempty with he|hne
  · simp only [he,card_empty,Nat.cast_zero,zero_mul,zero_add]
    exact Real.log_natCast_nonneg _
  obtain ⟨q,hq,hxq,hmin⟩ := hbig hne
  have hq' := (hg _ hq).pos
  have ht' := ((good.factors x).sub ht).pos
  have h := (Nat.floor_lt (Real.exp_pos _).le).mp hxq
  rw [Nat.cast_mul,← Real.lt_log_iff_exp_lt (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  have hb := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) R.card)
  linarith only [hb,log_bound hg hd q hmin]

end
end PrimePrefix
