import GoldbachChannel

/-!
# A localized zero or a large swap in one prescribed progression
-/

namespace SingleProgression
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests LocalStrip
  RestrictedStock NarrowLayers FineScale PairedBound CharacterTransfer ResidueSwap
  SwapAveraging SemiprimeReduction ShortStock LocalWeight
open scoped Classical
noncomputable section

def legal (N m : ℕ) := 2 ≤ m ∧ N.Coprime m ∧ (m:ℝ) ≤ L N^2

def large (N m : ℕ) (C : ℝ) :=
  ∃ S T, Shape N S T ∧ Tests C N S T ∧ placed N (fun n => m ∣ N-n) S T ∧
    volume N ≤ 32768 * (m.totient:ℝ) * S.card

theorem weight {N m : ℕ} [NeZero m] {A D : Finset ℕ} {E H : ℝ}
    (hl : 0 < L N) (hn : 1 ≤ root N) (hm : legal N m)
    (h : Supply N (multiple N m) E A D)
    (hE : 2*E ≤ H) (hp : 0 ≤ H) (hsmall : 6*8589934592*H*L N^2 ≤ volume N) :
    volume N ≤ 16384*(m.totient:ℝ)*mass A (hit N m) ∧ 6*H ≤ mass A (hit N m) := by
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hu : (m.totient:ℝ) ≤ L N^2 := (Nat.cast_le.mpr (Nat.totient_le m)).trans hm.2.2
  have hq : multiple N m m := ⟨1,le_rfl,by simpa using hn,by simp⟩
  have hcount := (abs_le.mp (LocalWeight.count hm.2.1 h.left hq)).1
  have hlarge : volume N ≤ 8192*A.card := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
    rw [vol]
    linarith only [h.large]
  have hl' := mul_le_mul_of_nonneg_left hcount hφ.le
  rw [mul_sub,mul_div_cancel₀ _ hφ.ne'] at hl'
  have h₁ : 6*8589934592*H*(m.totient:ℝ) ≤ volume N :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans hsmall
  have h₂ := mul_le_mul_of_nonneg_left hE hφ.le
  have h₃ : volume N ≤ 16384*(m.totient:ℝ)*mass A (hit N m) := by
    linarith only [hlarge,h₁,h₂,hl',mul_nonneg hφ.le hp]
  refine ⟨h₃,le_of_mul_le_mul_left ?_ hφ⟩
  linarith only [h₁,h₃,mul_nonneg hφ.le hp]

theorem legal_size :
    ∀ᶠ N : ℕ in atTop, 2*L N^2 < N ∧ L N^2 ≤ root N ∧ 1 ≤ root N := by
  filter_upwards [power 2 1, PrimeLayer.roots.eventually (eventually_ge_atTop 4)]
    with N h hl
  have he : root N ^ 2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  exact ⟨by nlinarith,by linarith,by linarith⟩

theorem alternative (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ allowance N a ε →
      ∀ m : ℕ, legal N m →
        Cross N a (multiple N m) ∨ large N m (index a ε) := by
  obtain ⟨K,hK,h⟩ := analytic
  filter_upwards [h,supply,rules a hε,background a hε K,negligible a hε,legal_size,
    grow.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with N ha hs hcost hb hne hn hl hn'
  intro hr m hm
  refine or_iff_not_imp_left.mpr fun hz => ?_
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm.1
  have : NeZero m := ⟨by omega⟩
  have hu := below hm' (hm.2.2.trans hn.2.1)
  obtain ⟨A,D,hh,hA,hD⟩ := hs a (multiple N m) K hK hu (ha a _ hu (closed N m) hz)
  have hw := weight (by linarith : 0 < L N) hn.2.2 hm hh hb.2.1 hb.2.2.1 hne
  obtain ⟨v,hv,hb'⟩ := RestrictedStock.base hh
  have hclose : close (root N) (allowance N a ε) A D (hit N m) (fun i => hit N m i*v) := by
    intro q _ χ hq
    have hmq : multiple N m (m*q) := ⟨q,NeZero.pos q,hq,dvd_refl _⟩
    have hg := LocalWeight.single hm.2.1 χ hmq hb'
    simp only [mul_one] at hg
    exact hg.trans hb.2.1
  have hw' : ∀ n : ℕ, hit N m n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    unfold hit
    split <;> simp
  obtain ⟨S,T,hS,hT,hd,hsize⟩ :=
    round_swap (g:=fun n => m ∣ N-n) (by exact_mod_cast hn') hl hh hA hD hw' hv
      (fun _ => supported hm.1 hm.2.2 hn.1) hclose hr hw.2 hcost.1 hcost.2.2.2
  refine ⟨S,T,hS,hT,hd,?_⟩
  linarith only [hw.1,mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (α:=ℝ) m.totient)]

end
end SingleProgression
