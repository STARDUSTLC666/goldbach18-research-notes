import GoldbachWaveMass

/-!
# Short-arc total variation of the centered complex pairing
-/

namespace WaveLocal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcDisk WaveBudget WaveUnits OrbitSieve MaskCapacity WaveMass

def cost (C : ℝ) := 2*localPrice C+1920*kappa C

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < cost C := by
  have := (WaveMass.pos hc).2
  have := OrbitSieve.positive hc
  unfold cost
  positivity

theorem major {q : ℕ} (X Y : Finset ℕ) (χ : DirichletCharacter ℂ q) :
    ‖residual X Y χ‖ ≤ mass ∅ X χ + mass ∅ Y χ + 2*(X.card:ℝ) := by
  have ht : test χ ∅ = 0 := by simp [test]
  have he := norm_sub_le (conj (test χ Y) * test χ X) ((X ∩ Y).card:ℂ)
  rw [norm_mul,Complex.norm_conj,Complex.norm_natCast] at he
  have hh : ((X ∩ Y).card:ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  rw [WaveBudget.residual,norm_mul,Complex.norm_ofNat,mass,mass,ht,sub_zero,sub_zero]
  linarith only [hh,he,sq_nonneg (‖test χ X‖-‖test χ Y‖),
    sq_nonneg ‖test χ X‖,sq_nonneg ‖test χ Y‖]

theorem size_bound :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ (_ : NeZero q), sqrt N < q → q ≤ N → Odd q →
      ∀ p : ℂ, ‖p‖ = 1 → ((disk q p (128/log N)).card:ℝ)*log N ≤ 960*N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually (eventually_ge_atTop 160),eventually_ge_atTop 4] with N hl hN
  change 160 ≤ log N at hl
  intro q hz hq hn ho p hp
  have hu : 0 < log N := by linarith only [hl]
  have h₂ : (2:ℝ) ≤ sqrt N :=
    (le_sqrt (by norm_num) (Nat.cast_nonneg N)).mpr (by norm_num;exact_mod_cast hN)
  have hd : 160 / log N * log N = 160 := div_mul_cancel₀ _ hu.ne'
  have ha := (ArcSize.sharp (by omega : 1 ≤ N) hq ho
    (by exact_mod_cast h₂.trans_lt hq : 2 < q) hp (by positivity : 0 < 160/log N)
    ((div_le_one hu).mpr hl) hd.ge).2
  have hs : disk q p (128/log N) ⊆ disk q p (160/log N) := by
    intro χ hχ
    exact mem_filter.mpr ⟨(mem_filter.mp hχ).1,
      (mem_filter.mp hχ).2.trans (div_le_div_of_nonneg_right (by norm_num) hu.le)⟩
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans ha) hu.le).trans ?_
  have hh : (q.totient:ℝ) ≤ N := by exact_mod_cast (Nat.totient_le q).trans hn
  linarith only [hh,congrArg (fun y => y*(q.totient:ℝ)) hd]

theorem variation {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X Y : Finset ℕ, Side D A X → Side D A Y → ∀ q : ℕ, ∀ (_ : NeZero q),
      sqrt N < q → q ≤ N → Odd q → ∀ p : ℂ, ‖p‖ = 1 →
      ∑ χ ∈ disk q p (128/log N), ‖residual X Y χ‖ ≤ cost C*N*base N := by
  filter_upwards [size_bound,WaveMass.short hc,cardinal hc,ProfileSquares.asymptotics]
    with N h hw hk hn
  intro D A hs ht X Y hx hy q hz hl hq ho p hp
  have ha := h q hz hl hq ho p hp
  have hu := (size hs hx).trans (hk D A hs ht)
  have hb := mul_le_mul_of_nonneg_left hu
    (Nat.cast_nonneg (α:=ℝ) (disk q p (128/log N)).card)
  have he := mul_le_mul_of_nonneg_right ha
    (mul_nonneg (OrbitSieve.positive hc).le (base_nonneg hn.2.1))
  refine (sum_le_sum (s:=disk q p (128/log N)) fun χ _ => major X Y χ).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← localEnergy,← localEnergy,cost]
  linarith only [hw D A hs ht X hx q hz hq ho p hp,hw D A hs ht Y hy q hz hq ho p hp,hb,he]

end
end WaveLocal
