import GoldbachLocalTransfer

/-!
# One exceptional set for the truncation error and one for the unbalanced additions
-/

namespace CommonErrors
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer
open scoped Classical
noncomputable section

def rate (N : ℕ) := (N:ℝ) / (log N)^3
def extra (C : ℝ) := C + 69
def abandoned (C : ℝ) (N : ℕ) (A : Finset ℕ) := A \ balanced (extra C) N A
def flag (R : Finset ℕ) (n : ℕ) : ℝ := if n ∈ R then 1 else 0
def high (N : ℕ) (f : ℕ → ℝ) :=
  PeriodMax.large N (level N ^ 2) f ((log N)^22) (rate N)
def bad (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  high N (LocalSieve.tail N) ∪ high N (flag (abandoned C N A))

theorem max_bound :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, (∑ n ∈ range N, f n ^ 2) ≤ 2^31 * (N:ℝ) / (log N)^35 →
    ((high N f).card:ℝ) ≤ unitError N := by
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.grow.eventually
    (eventually_ge_atTop (9 * 2^31))] with N h hl
  change 9 * 2^31 ≤ log N at hl
  intro f hf
  have hp := zero_lt_one.trans_le h.2.1
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.1
  have hQ : ((level N ^ 2:ℕ):ℝ)^4 ≤ N := by
    rw [Nat.cast_pow,← pow_mul]
    exact (level_power h.1).trans (Real.sqrt_le_iff.mpr ⟨hn.le,le_self_pow₀
      (by exact_mod_cast h.1) (by decide)⟩)
  have h₁ := PeriodMax.weak hQ f (by positivity : 0 ≤ (log N)^22) (rate N)
  apply le_of_mul_le_mul_right _ (show 0 < (rate N)^2 by unfold rate; positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_)
  have h₂ := hl.trans (le_self_pow₀ h.2.1 (by decide : 2 ≠ 0))
  unfold rate unitError
  field_simp
  linarith only [h₂]

theorem omitted {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ((abandoned C N A).card:ℝ) ≤ 2 * (N:ℝ) / (log N)^35 := by
  filter_upwards [ProfileSquares.asymptotics,scale_bound (WideRows.wider C 35)] with N hn hb
  intro D A hs ht
  have hl := hn.2.1
  have hp := zero_lt_one.trans_le hl
  have hw : 0 ≤ WideRows.wider C 35 := by unfold WideRows.wider; positivity
  have h₀ : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  have he : extra C + 1 = WideRows.wider C 35 := by unfold extra WideRows.wider; norm_num; ring
  unfold abandoned balanced
  rw [he]
  refine (WeightedCore.outside hs ht (price hw hl h₀).1 hl hb).trans
    ((WideRows.rescale hc hl h₀ 35).trans ?_)
  exact div_le_div_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hl)) (by positivity)

theorem count (m b N : ℕ) (R : Finset ℕ) (h : ∀ n ∈ R, n < N) :
    cost N m b (flag R) = ((slice m b R).card:ℝ) := by
  have he : (slice m b (range N)).filter (fun n => n ∈ R) = slice m b R := by
    ext n
    simp only [LocalTransfer.slice,mem_filter,mem_range]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun ht => ⟨⟨h n ht.1,ht.2⟩,ht.1⟩⟩
  unfold cost flag
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

theorem size {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ((bad C N A).card:ℝ) ≤ 2 * unitError N := by
  filter_upwards [ProfileSquares.asymptotics,omitted hc,max_bound] with N hn ho hh
  intro D A hs ht
  let R := abandoned C N A
  have hm : ∑ n ∈ range N, flag R n ^ 2 ≤ 2^31 * (N:ℝ) / (log N)^35 := by
    have h : ∑ n ∈ range N, flag R n ^ 2 ≤ (R.card:ℝ) := by
      simp only [flag,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
        sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
    exact h.trans ((ho D A hs ht).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^31) (Nat.cast_nonneg _))
      (pow_nonneg (log_natCast_nonneg _) _)))
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hh _ (moment hn.1 hn.2.1)) (hh _ hm))
  exact_mod_cast card_union_le (high N (LocalSieve.tail N)) (high N (flag R))

theorem safe {N n m : ℕ} {f : ℕ → ℝ} (hn : n < N) (hh : n ∉ high N f)
    (hm : 1 ≤ m) (hQ : m ≤ level N ^ 2) (ht : tau m ≤ (log N)^22) :
    cost N m n f ≤ rate N / m := by
  have hp : 0 ≤ rate N := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (log_natCast_nonneg _) _)
  rw [pay (by positivity : (m:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right
    ((PeriodMax.outside hn hh hm hQ ht).resolve_right hp.not_gt).le (Nat.cast_nonneg _)

end
end CommonErrors
