import GoldbachRareWindow

/-!
# A growing run of consecutive even targets at the pointwise U4 scale
-/

namespace RareRun
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareCover RareShift RareWindow BalanceLevels FreeMain
open MarkedUniform (levelZ)

def width (N : ℕ) := ⌊log (log N)⌋₊ + 1
def block (N : ℕ) := (Ico N (N+width N)).filter Even
def price := 72 + 16 * RareWindow.mass

def blocked (N : ℕ) (A U : Finset ℕ) :=
  U.filter fun x => ∀ y ∈ block N, ¬ (y-x).Prime ∧ y-x ∉ A ∧
    ∃ p ∈ (levelZ N).primesLE, p ∣ y-x

theorem positive : 0 < price := by
  unfold price
  linarith only [RareWindow.nonneg]

theorem starts {N : ℕ} (he : Even N) : N ∈ block N :=
  mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩,he⟩

theorem allowed :
    ∀ᶠ N : ℕ in atTop, budget price N (block N) (fun _ => 1) := by
  filter_upwards [RareWindow.interval,eventually_ready,eventually_ge_atTop 2] with N hi hn h₂
  have hl := zero_lt_one.trans_le hn.hl
  have hw : (width N:ℝ) ≤ 2 * log (log N) := by
    rw [width,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hn.hll),hn.hll]
  have hv : width N ≤ N := by
    have hb := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) from Nat.cast_pos.mpr hn.hn)
    exact Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hw,hb,hn.hL,hn.hll])
  have ht : N+width N ≤ N^2 :=
    (Nat.add_le_add_left hv N).trans (by rw [← two_mul,sq]; exact Nat.mul_le_mul_right _ h₂)
  have hsub : block N ⊆ Icc 1 (N^2) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨hn.hn.trans ha,hb.le.trans ht⟩
  constructor
  · exact fun y hy => ⟨(mem_Icc.mp (hsub hy)).1,(mem_filter.mp hy).2,zero_le_one⟩
  simp only [one_mul]
  have he := hi N (width N) (block N) (filter_subset _ _) hsub
  have := RareWindow.nonneg
  unfold price
  linarith only [he,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 24+8*RareWindow.mass)]

theorem inclusion {N : ℕ} {A U : Finset ℕ} (hu : ∀ x ∈ U, x < N) :
    unpaid N A U (block N) (fun _ => 1) ⊆ blocked N A U := by
  intro x hx
  obtain ⟨hx,hf⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  intro y hy
  have ho : ¬ contact N y A x := by
    intro h
    apply (not_le_of_gt hf)
    unfold overlap
    have hw := single_le_sum (f:=fun a => if contact N a A x then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hy
    rw [ite_eq_left h] at hw
    exact hw
  have he := (hu x hx).trans_le (mem_Ico.mp (mem_filter.mp hy).1).1
  refine ⟨fun h => ho (Or.inl h),fun h => ho (Or.inr (Or.inl h)),?_⟩
  by_contra! h
  exact ho (Or.inr (Or.inr ⟨he,h⟩))

theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
        (U.card:ℝ) ≤ (blocked N A U).card + (coeff C + 21) * price * scale N := by
  filter_upwards [fractional hc,allowed] with N h hb
  intro D A hs ht U hu
  have hv : ∀ x ∈ U, x < N := fun x hx => hu.elim
    (fun hi => (hs.1 x (hi hx)).2) (fun hi => (hs.2.1 x (hi hx)).2.1)
  exact (h D A hs ht U hu _ _ _ hb).trans
    (add_le_add (Nat.cast_le.mpr (card_le_card (inclusion hv))) le_rfl)

def Residual : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ U : Finset ℕ, (U = D ∨ U = A) ∧ ((blocked N A U).card:ℝ) ≤ M * scale N

theorem exact_run : Published ↔ Residual := by
  constructor
  · intro h C hc
    obtain ⟨M,H,hM,_,hm⟩ := h C hc
    refine ⟨M,hM,?_⟩
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop H)] with N hn
    intro he D A hs ht
    have hp := hm N D A he hn hs.1 hs.2.1 hs.2.2.1
      ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
    exact ⟨D,Or.inl rfl,(Nat.cast_le.mpr (card_le_card (filter_subset _ D))).trans
      (hp.trans_eq (by unfold scale; ring))⟩
  · intro h
    rw [RareCover.exact_cover]
    intro C hc
    obtain ⟨M,hM,hu⟩ := h C hc
    refine ⟨price,M,positive,hM,?_⟩
    filter_upwards [hu,allowed] with N hN hb
    intro he D A hs ht
    obtain ⟨U,ho,hh⟩ := hN he D A hs ht
    have hv : ∀ x ∈ U, x < N := by
      rcases ho with rfl|rfl
      · exact fun x hx => (hs.1 x hx).2
      exact fun x hx => (hs.2.1 x hx).2.1
    exact ⟨U,block N,fun _ => 1,ho,starts he,le_rfl,hb,
      (Nat.cast_le.mpr (card_le_card (inclusion hv))).trans hh⟩

end
end RareRun
