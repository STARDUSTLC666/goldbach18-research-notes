import GoldbachCover
import GoldbachTranslate

/-!
# Fractional covers by arbitrary small divisors of complements

We cap the total credit at each element, so overlaps cannot increase its
contribution above one. The transfer error is charged only once per side.
-/

namespace FractionalCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts
open scoped Classical
noncomputable section

def rows (N : ℕ) := Icc 1 (level N)

def cost (N : ℕ) (w : ℕ → ℝ) := ∑ m ∈ rows N, w m / (m.totient:ℝ)

def credit (N : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ m ∈ rows N, if m ∣ N-n then w m else 0

def mass (N : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :=
  ∑ n ∈ S, min 1 (credit N w n)

def full (N : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  ∀ n ∈ S, 1 ≤ credit N w n

def score (N : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :=
  ∑ m ∈ rows N, w m * ReflectedCounts.size N m S

theorem count {N : ℕ} {S : Finset ℕ} (w : ℕ → ℝ) (hs : ∀ n ∈ S, n < N) :
    mass N w S ≤ score N w S := by
  refine (sum_le_sum (s:=S) (fun n _ => min_le_right (1:ℝ) (credit N w n))).trans_eq ?_
  unfold credit score
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hf : S.filter (fun n => m ∣ N-n) = atMod N m S := by
    ext n
    by_cases hn : n ∈ S
    · rw [mem_filter,mem_at (hs n hn).le]
    simp [atMod,fiber,hn]
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem remove {N : ℕ} {S V : Finset ℕ} (w : ℕ → ℝ) (hs : ∀ n ∈ S, n < N)
    (hv : V ⊆ S) :
    mass N w S ≤ score N w V + ((S \ V).card:ℝ) := by
  have h : mass N w (S \ V) ≤ ((S \ V).card:ℝ) := by
    refine (sum_le_sum (s:=S \ V) (fun n _ => min_le_left (1:ℝ) (credit N w n))).trans_eq ?_
    simp
  have e : mass N w S = mass N w V + mass N w (S \ V) := by
    unfold mass
    rw [add_comm,sum_sdiff hv]
  rw [e]
  exact add_le_add (count w (fun n hn => hs n (hv hn))) h

theorem transfer {C : ℝ} {N : ℕ} {D A : Finset ℕ} {w : ℕ → ℝ}
    (hs : Shape N D A) (hl : 1 ≤ level N) (hr : level N ≤ limit C N)
    (hw : ∀ m ∈ rows N, w m ∈ Set.Icc (0:ℝ) 1) :
    let b := score N w (strip C N A) + ∑ m ∈ Icc 1 (limit C N), error C N D A m
    mass N w D ≤ b ∧ mass N w A ≤ b := by
  let V := strip C N A
  let E := error C N D A
  have hp (m : ℕ) : 0 ≤ E m := abs_nonneg _
  have hv : V ⊆ A := fun _ h => (mem_core.mp h).1
  constructor
  · refine (count w (fun n hn => (hs.1 n hn).2)).trans ?_
    have hsub : rows N ⊆ Icc 1 (limit C N) := Icc_subset_Icc (le_refl _) hr
    refine le_trans ?_ (add_le_add_right (sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => hp i)) _)
    unfold score
    rw [← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    have h : ReflectedCounts.size N m D - ReflectedCounts.size N m V ≤ E m := le_abs_self _
    have h' := (mul_le_mul_of_nonneg_left h (hw m hm).1).trans
      (mul_le_of_le_one_left (hp m) (hw m hm).2)
    rw [mul_sub] at h'
    exact sub_le_iff_le_add'.mp h'
  refine (remove w (fun n hn => (hs.2.1 n hn).2.1) hv).trans (add_le_add_right ?_ _)
  have h1 : 1 ∈ Icc 1 (limit C N) := mem_Icc.mpr ⟨le_rfl,hl.trans hr⟩
  refine le_trans ?_ (single_le_sum (f:=E) (fun i _ => hp i) h1)
  have h : ((A \ V).card:ℝ) + V.card = A.card := by
    rw [← Nat.cast_add,card_sdiff_add_card_eq_card hv]
  change ((A \ V).card:ℝ) ≤ |ReflectedCounts.size N 1 D - ReflectedCounts.size N 1 V|
  simp only [ReflectedCounts.size,atMod,fiber,Nat.mod_one,filter_true,hs.2.2.1]
  exact (eq_sub_of_add_eq h).le.trans (le_abs_self _)

def upper (C : ℝ) (N : ℕ) (w : ℕ → ℝ) :=
  cost N w * (coeff (C+259) * base N * (32*log N)) + 4*N/(log N)^4

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ w : ℕ → ℝ, (∀ m ∈ rows N, w m ∈ Set.Icc (0:ℝ) 1) →
      mass N w D ≤ upper C N w ∧ mass N w A ≤ upper C N w := by
  filter_upwards [AveragedRow.progression (show 0 ≤ C+259 by positivity),
    total_error hc, ProfileSquares.asymptotics, scale_bound C] with N hf ht hn hb
  intro he D A hs htests w hw
  have hl := (positives hn.2.2.1).1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hl
  have hr : level N ≤ limit C N := Nat.le_floor
    ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans (wide_cut hc hn.2.1 (level_power hn.1) hb))
  have hu : score N w (strip C N A) ≤ cost N w * (coeff (C+259) * base N * (32*log N)) := by
    unfold score cost
    rw [sum_mul]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    have hφ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr hm₁)
    have hh := hf he m hm₁ hm₂ A (fun n h => (hs.2.1 n h).2.1)
    rw [balanced,show C+259+1=C+260 by ring] at hh
    have h := mul_le_mul_of_nonneg_left hh (div_nonneg (hw m hm).1 hφ.le)
    rwa [← mul_assoc,div_mul_cancel₀ _ hφ.ne'] at h
  have h := transfer hs hl hr hw
  have h' := add_le_add hu (ht D A hs htests)
  exact ⟨h.1.trans h',h.2.trans h'⟩

theorem complete {N : ℕ} {S : Finset ℕ} {w : ℕ → ℝ} (h : full N w S) :
    mass N w S = S.card := by
  calc
    _ = ∑ _n ∈ S, (1:ℝ) := sum_congr rfl (fun n hn => min_eq_left (h n hn))
    _ = _ := by simp

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ w : ℕ → ℝ, (∀ m ∈ rows N, w m ∈ Set.Icc (0:ℝ) 1) →
      ∀ K : ℝ, log N * cost N w ≤ K * log (log N) →
      full N w D ∨ full N w A → (D.card:ℝ) ≤ (32*coeff (C+259)*K+4)*scale N := by
  filter_upwards [estimate hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht w hw K hk hf
  have h₁ : (D.card:ℝ) ≤ upper C N w := by
    obtain ⟨hd,ha⟩ := h he D A hs ht w hw
    rcases hf with hf|hf
    · rwa [complete hf] at hd
    rw [hs.2.2.1]
    rwa [complete hf] at ha
  have hl := hn.2.1
  have he' := hn.2.2.1
  have hp : 0 < log N := zero_lt_one.trans_le hl
  have h₂ := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (show 0 ≤ 32*coeff (C+259) from mul_nonneg (by norm_num)
      (coeff_pos (by positivity)).le) (base_nonneg hl))
  have h₃ : (N:ℝ)/(log N)^4 ≤ scale N := by
    unfold scale
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity : 0 < log N^3)
      (pow_le_pow_right₀ hl (by decide : 3 ≤ 4))).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he')) (by positivity))
  refine h₁.trans ?_
  unfold upper
  rw [add_mul,mul_div_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  rw [← base_scale]
  exact le_trans (le_of_eq (by ring)) (h₂.trans_eq (by ring))

end
end FractionalCover
