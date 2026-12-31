import GoldbachLongMatching

/-!
# Disjoint assignments for a list of moduli, with repetitions allowed
-/

namespace LongPacking
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProfileFamily ProfileTypical ProfileVariation LongMatching

def roomFor (N : ℕ) (I : Finset ℕ) := 2 * (I.card:ℝ) * sqrt N ≤ unitError N

theorem available {C : ℝ} {N q d : ℕ} {D A I : Finset ℕ}
    (hf : roomFor N I) (hq : 1 ≤ q) (hq' : LongProfile.allowed N q) (hd : d < N)
    (hp : part N (N-d) ≤ level N) (ht : plenty C N q D A (label N q d)) :
    2 * I.card ≤ ((balanced C N A).filter fun a => label N q a = label N q d).card := by
  have hm := part_pos N (Nat.sub_pos_of_lt hd)
  have h₀ : (q:ℝ) * part N (N-d) ≤ sqrt N :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) (Nat.cast_nonneg _)).trans hq'
  have h : 2 * (I.card:ℝ) ≤ threshold N q (label N q d) := by
    change _ ≤ unitError N / (q:ℝ) * (part N (N-d):ℝ)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_assoc,
      mul_comm (part N (N-d):ℝ)]
    exact (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans hf
  have h' := h.trans ht.2.1
  unfold countAt at h'
  exact_mod_cast h'

theorem simultaneous {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ (Q : ℕ → ℕ) (I : Finset ℕ), roomFor N I → (∀ i ∈ I, 1 ≤ Q i ∧ LongProfile.allowed N (Q i)) →
      ∃ f V, system C N D A I Q f V := by
  filter_upwards [LongMatching.plentiful hC] with N h
  intro D A hs ht Q I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨fun _ _ => 0,fun _ => ∅,by simp [system]⟩
  | @insert j I hj ih =>
    intro hfit hq
    have hsub : I ⊆ insert j I := subset_insert _ _
    have hfit' : roomFor N I := by
      apply le_trans _ hfit
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num)) (sqrt_nonneg _)
    obtain ⟨f,V,hf,hdiff⟩ := ih hfit' (fun i hi => hq i (hsub hi))
    obtain ⟨hq₁,hq₂⟩ := hq j (mem_insert_self _ _)
    obtain ⟨g,hg,U,hu,hb,hm⟩ := h (Q j) hq₁ hq₂ D A hs ht
    have h₁ : balanced C N A ⊆ A := fun _ ha => (SemiprimeReduction.mem_core.mp ha).1
    obtain ⟨p,hp,hp'⟩ := ProfileAvoid.reassign hs.2.2.1 hu h₁
      (hg.injOn.mono (fun _ hd => hu hd)) (N:=N) (q:=Q j) (I:=I) (f:=f)
      (fun d hd => ⟨(hm d hd).1,(hm d hd).2.1⟩)
      (fun d hd => available hfit' hq₁ hq₂ (hs.1 _ (hu hd)).2 (hm d hd).2.2.1 (hm d hd).2.2.2)
      (fun i hi => (hf i hi).1.injOn)
    refine ⟨Function.update f j p,Function.update V j U,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi'
      · simp only [Function.update_self]
        exact ⟨hp,hu,hb,fun d hd => ⟨(hp' d hd).1,(hp' d hd).2.1,(hm d hd).2.2⟩⟩
      · have hne : i ≠ j := fun heq => hj (heq ▸ hi')
        simp only [Function.update_of_ne hne]
        exact hf i hi'
    · intro i hi k hk hne
      by_cases hi' : i = j
      · subst i
        simp only [Function.update_self,Function.update_of_ne hne.symm]
        exact fun d hd _ => (hp' d hd).2.2 k ((mem_insert.mp hk).resolve_left hne.symm)
      · have hiI := (mem_insert.mp hi).resolve_left hi'
        by_cases hk' : k = j
        · subst k
          simp only [Function.update_self,Function.update_of_ne hi']
          exact fun d _ hd => ((hp' d hd).2.2 i hiI).symm
        · simp only [Function.update_of_ne hi',Function.update_of_ne hk']
          exact hdiff i hiI k ((mem_insert.mp hk).resolve_left hk') hne

def width (N : ℕ) := (level N)^7
def list (N : ℕ) := Icc 1 (width N)

theorem size (N : ℕ) : (list N).card = width N := by simp [list]

theorem admissible {N q : ℕ} (hn : 1 ≤ N) (hq : q ≤ width N) :
    LongProfile.allowed N q := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (Nat.cast_nonneg _)).trans ?_
  rw [width,Nat.cast_pow,← pow_succ]
  exact level_power hn

theorem capacity :
    ∀ᶠ N : ℕ in atTop, 1 ≤ width N ∧ roomFor N (list N) := by
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.logpower 1 96,
    eventually_gt_atTop 1] with N h he hn
  change 96*log (log N)^1 ≤ log N at he
  rw [pow_one] at he
  have h₀ : (1:ℝ) < N := by exact_mod_cast hn
  have hx := (positives h.2.2.1).1
  have hl := zero_lt_one.trans_le h.2.1
  have hw : (1:ℝ) ≤ level N := by exact_mod_cast hx
  have hu : log (level N) ≤ log N / 16 :=
    (log_le_log (zero_lt_one.trans_le hw) (Nat.floor_le
      (Real.exp_pos (log N / 16)).le)).trans_eq (Real.log_exp _)
  have hp := h.2.2.1
  have h₂ : log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  refine ⟨one_le_pow₀ hx,?_⟩
  rw [roomFor,size,width,Nat.cast_pow,unitError,← log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_sqrt (Nat.cast_nonneg _),Real.log_div (by positivity) (by positivity),
    Real.log_pow]
  norm_num
  linarith only [he,hu,h₂,hp]

theorem all {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∃ f V, system C N D A (list N) id f V := by
  filter_upwards [simultaneous hc,capacity,eventually_ge_atTop 1] with N h hf hn
  intro D A hs ht
  exact h D A hs ht id (list N) hf.2 (fun _ hi =>
    ⟨(mem_Icc.mp hi).1,admissible hn (mem_Icc.mp hi).2⟩)

end
end LongPacking
