import GoldbachOne
import GoldbachFamily

/-!
# Matching upper bound and an exact criterion for prescribed progressions
-/

namespace LaneBound
open Finset Filter Real TwistLevels PairedAsymptotic MaskCapacity ClassCapacity
  ProfileDivisors FractionalCover CharacterTransfer SwapAveraging SemiprimeReduction
  FineScale LocalWeight FixedCapacity SingleProgression LocalStrip PairedBound
open scoped Classical
noncomputable section

def restricted (N m : ℕ) (S : Finset ℕ) := ∀ n ∈ S, m ∣ N-n
def factor (C : ℝ) := 32*coeff (C+259)+4

theorem factor_pos {C : ℝ} (hc : 0 ≤ C) : 0 < factor C := by
  have := coeff_pos (show 0 ≤ C+259 by positivity)
  unfold factor
  positivity

theorem price {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ L N^2 →
      restricted N m D ∨ restricted N m A →
        (m.totient:ℝ)*D.card ≤ factor C*volume N := by
  filter_upwards [FractionalCover.estimate hc,ClassParameters.levels,
    grow.eventually (eventually_gt_atTop 1),grow₂.eventually (eventually_ge_atTop 1)]
    with N h hh hl he
  intro hn D A hs ht m hm hu hr
  have hl' : 0 < L N := by linarith
  have hφ : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hφ' := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le m)).trans hu
  have hrow : m ∈ rows N := mem_Icc.mpr ⟨hm,Nat.cast_le (α:=ℝ) |>.mp
    (hu.trans ((pow_le_pow_right₀ hl.le (by decide : 2 ≤ 5)).trans hh.2.2.1))⟩
  let w : ℕ → ℝ := fun d => if d=m then 1 else 0
  have hw : ∀ d ∈ rows N, w d ∈ Set.Icc (0:ℝ) 1 := by
    intro d _
    unfold w
    split <;> simp
  have hcost : cost N w = 1/(m.totient:ℝ) := by
    unfold cost
    rw [sum_eq_single_of_mem m hrow]
    · simp [w]
    intro d _ hd
    simp [w,hd]
  have hf {S : Finset ℕ} (hr : restricted N m S) : FractionalCover.full N w S := by
    intro n ha
    unfold credit
    rw [sum_eq_single_of_mem m hrow]
    · simp [w,hr n ha]
    intro d _ hd
    simp [w,hd]
  have hb : (D.card:ℝ) ≤ FractionalCover.upper C N w := by
    obtain ⟨hD,hA⟩ := h hn D A hs ht w hw
    rcases hr with hr|hr
    · rwa [complete (hf hr)] at hD
    rw [hs.2.2.1]
    rwa [complete (hf hr)] at hA
  have hv : (m.totient:ℝ) * (4*N / L N^4) ≤ 4*volume N := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),show L N ^ 4 = L N^2 * L N^2 by ring,
      ← mul_assoc (4*volume N),mul_assoc 4 (volume N),vol]
    linarith only [mul_le_mul_of_nonneg_right hφ' (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)*L N^2)]
  unfold FractionalCover.upper at hb
  rw [hcost] at hb
  have hx := mul_le_mul_of_nonneg_left hb hφ.le
  rw [mul_add,← mul_assoc,mul_one_div,div_self hφ.ne',one_mul] at hx
  change (m.totient:ℝ)*D.card ≤ coeff (C+259)*base N*(32*L N) + _ at hx
  unfold factor
  rw [add_mul]
  exact hx.trans (add_le_add (by unfold volume; exact le_of_eq (by ring)) hv)

def Capacity (C : ℝ) (f : ℕ → Finset ℕ → Finset ℕ → Prop) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → f N D A →
      (D.card:ℝ) ≤ B*scale N

theorem of_full (h : Published) {C : ℝ} (hc : 0 ≤ C) (f) : Capacity C f := by
  obtain ⟨B,H,hB,_,ht⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)]
    with N hn
  intro he D A hs ht' _
  have hu := ht N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht'
  exact hu.trans_eq (by unfold scale; ring)

def lane (N m : ℕ) (D A : Finset ℕ) : Prop :=
  (∀ n ∈ D, ShortStock.primeBox N n ∧ m ∣ N-n) ∧
  (∀ n ∈ A, ShortStock.productBox N n ∧ m ∣ N-n)

def family (P : ℕ → ℕ → Prop) (N : ℕ) (D A : Finset ℕ) :=
  ∃ m, legal N m ∧ P N m ∧ lane N m D A

def balanced (P : ℕ → ℕ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
    ∀ m : ℕ, legal N m → P N m → L N ≤ K*(m.totient:ℝ)*ell N

theorem no_pair {N m : ℕ} {D A : Finset ℕ} (hs : Shape N D A) (hm : legal N m)
    (hn : 2*L N^2 < N) (h : lane N m D A) : ¬ represented N := by
  have hem : paired N D = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p h' => ?_
    obtain ⟨hd,hp⟩ := mem_filter.mp h'
    obtain ⟨hb,hv⟩ := h.1 p hd
    have h2 : 2*m < N := by exact_mod_cast (show 2*(m:ℝ) < N by linarith [hm.2.2])
    rcases (Nat.dvd_prime hp).mp hv with he|he <;> have := hm.1 <;> have := hb.2 <;> omega
  have hk := pair_cover hs
  rw [hem,card_empty,mul_zero] at hk
  rw [represented_iff,← card_pos]
  exact not_lt.mpr hk

theorem sufficient {C : ℝ} (hc : 0 ≤ C) {P} (h : balanced P) :
    Capacity C (family P) := by
  obtain ⟨K,hK,hk⟩ := h
  refine ⟨factor C*K,mul_pos (factor_pos hc) hK,?_⟩
  filter_upwards [price hc,legal_size,hk,grow.eventually (eventually_ge_atTop 1)]
    with N hp hn ht hl
  rintro he D A hs hT ⟨m,hm,hm',hh⟩
  have h1 := ht he (no_pair hs hm hn.1 hh) m hm hm'
  have hm₁ : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm.1
  have h2 := hp he D A hs hT m hm₁ hm.2.2 (Or.inl fun p h => (hh.1 p h).2)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr hm₁))
  rw [← base_scale]
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (factor_pos hc).le
    (MaskCapacity.base_nonneg hl))
  change _ ≤ _ * (_ * (ell N * base N))
  unfold volume at h2
  linarith only [h2,h3]

end
end LaneBound
