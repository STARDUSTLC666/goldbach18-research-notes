import GoldbachOrient

/-!
# Repair a rounded selection with a separate allowance for forced endpoints

This refines SupportRound.correct and SmallRound.supported. The error of
the initial selection need not dominate the number of representations.
-/

namespace OrientedRepair
open Finset Real RoundTests RoundRepair RoundApply ResidueSwap SwapAveraging PairedBound
  TwistLevels CharacterTransfer SemiprimeReduction
open scoped Classical
noncomputable section

theorem correct {N : ℕ} {U V : Finset ℕ} {M E : ℝ} (hu : U ⊆ original N)
    (hv : ∀ a ∈ V, safe N a) (hm : ((high N).card:ℝ) + E ≤ M) (h₁ : |(U.card:ℝ)-M| ≤ E) (h₂ : |(V.card:ℝ)-M| ≤ E)
    (ht : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
      ‖test χ V - test χ U‖ ≤ E) :
    ∃ D A, Shape N D A ∧ D ⊆ U ∪ high N ∧ high N ⊆ D ∧ A ⊆ V ∧
      M-E ≤ (D.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A - test χ D‖ ≤ 5*E + 2*((high N).card:ℝ) := by
  let R := high N
  let S := U ∪ R
  have hs : R ⊆ S := subset_union_right
  have hsub : U ⊆ S := subset_union_left
  have h₃ : (U.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hsub)
  have h₄ : (S.card:ℝ) ≤ (U.card:ℝ) + R.card := by exact_mod_cast card_union_le U R
  have hr' : (R.card:ℝ) + E ≤ M := hm
  obtain ⟨hl,hb⟩ := abs_le.mp h₁
  obtain ⟨hh,ha⟩ := abs_le.mp h₂
  let k := min S.card V.card
  have hlk : M-E ≤ (k:ℝ) := by
    unfold k
    rw [Nat.cast_min]
    exact le_min (by linarith) (by linarith)
  have hrk : R.card ≤ k := by exact_mod_cast (show (R.card:ℝ) ≤ k by linarith)
  obtain ⟨D,hD,hrD,heD⟩ := trim hs hrk (min_le_left _ _)
  obtain ⟨A,hA,heA⟩ := exists_subset_card_eq (show k ≤ V.card from min_le_right _ _)
  have hS : S ⊆ original N := union_subset hu ((high_sub N).trans (filter_subset _ _))
  refine ⟨D,A,shape_high (hD.trans hS) (fun a h => hv a (hA h)) (heD.trans heA.symm) hrD,
    hD,hrD,hA,by rwa [heD],?_⟩
  intro q _ χ hq
  have hV := diff χ hA
  have hU := diff χ hsub
  have hD' := diff χ hD
  rw [heA] at hV
  rw [heD] at hD'
  have h₀ := norm_sub_le_norm_sub_add_norm_sub (test χ A) (test χ V) (test χ D)
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (test χ V) (test χ U) (test χ D)
  have h₆ := norm_sub_le_norm_sub_add_norm_sub (test χ U) (test χ S) (test χ D)
  rw [norm_sub_rev (test χ A) (test χ V)] at h₀
  rw [norm_sub_rev (test χ U) (test χ S)] at h₆
  linarith only [hV,hU,hD',h₀,h₅,h₆,ht q χ hq,h₄,ha,hb,hlk]

theorem lift {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (hg : 100000*L N ≤ root N) (hn : 320000000000*ell N ≤ L N)
    {A D : Finset ℕ} (ha : A.card*L N^2 ≤ 16*ell N*N) (hd : D ⊆ original N)
    {w v : ℕ → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hv : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a ∈ A, w a ≠ 0 → safe N a)
    {E : ℝ} (he : root N / 100 ≤ E) (hm : 6*E + ((representations N).card:ℝ) ≤ mass A w) (ht : close (Real.sqrt N) E A D w v) :
    ∃ D' A', Shape N D' A' ∧
      D' ⊆ (D.filter fun n => v n ≠ 0) ∪ high N ∧ high N ⊆ D' ∧
      A' ⊆ A.filter (fun a => w a ≠ 0) ∧ mass A w / 2 ≤ (D'.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A' - test χ D'‖ ≤ 15*E + 1 + ((representations N).card:ℝ) := by
  have hsq := Real.one_le_sqrt.mpr hN
  have hx := totals hsq ht
  have hp : 0 ≤ E := (div_nonneg (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 100)).trans he
  have hr : ((high N).card:ℝ) ≤ (representations N).card := Nat.cast_le.mpr (card_le_card (high_sub N))
  have hr' : 2*((high N).card:ℝ) ≤ (representations N).card + 1 := by exact_mod_cast high_cost N
  have hw' : mass A w ≤ (A.card:ℝ) := by
    simpa [mass] using sum_le_sum (s:=A) (fun p _ => (hw p).2)
  have hd' : mass D v ≤ 2*A.card := by linarith [(abs_le.mp hx).1]
  have hl' : 0 < L N := by linarith
  have cut (m : ℝ) (h : m ≤ 2*A.card) : 10000000000*m*L N ≤ N := by
    apply le_of_mul_le_mul_right _ hl'
    linarith only [ha,mul_le_mul_of_nonneg_right h (sq_nonneg (L N)),
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) N)]
  obtain ⟨U,hu,h₁,h₂⟩ := SmallRound.select hN hl hg D v hv (cut _ hd')
  obtain ⟨V,hV,h₃,h₄⟩ := SmallRound.select hN hl hg A w hw (cut _ (by linarith))
  have hU : |(U.card:ℝ) - mass A w| ≤ 3*E := by
    rw [abs_le] at h₁ hx ⊢
    constructor <;> linarith
  have hsafe (a : ℕ) (h : a ∈ V) : safe N a :=
    hs a (mem_filter.mp (hV h)).1 (mem_filter.mp (hV h)).2
  have htest (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ Real.sqrt N) :
      ‖test χ V - test χ U‖ ≤ 3*E := by
    have huq : q ≤ N := by
      exact Nat.cast_le (α:=ℝ) |>.mp (hq.trans (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩))
    have h₅ := h₄ q χ huq
    have h₆ := h₂ q χ huq
    rw [norm_sub_rev] at h₆
    refine (norm_sub_le_norm_sub_add_norm_sub _ (weighted χ A w) _).trans ?_
    refine (add_le_add h₅ ((norm_sub_le_norm_sub_add_norm_sub _ (weighted χ D v) _).trans
      (add_le_add (ht q χ hq) h₆))).trans ?_
    linarith
  obtain ⟨D',A',hg,hdu,hdr,hav,hh,hk⟩ := correct (hu.trans ((filter_subset _ _).trans hd)) hsafe (by linarith : ((high N).card:ℝ) + 3*E ≤ mass A w) hU (h₃.trans (by linarith)) htest
  refine ⟨D',A',hg,hdu.trans (union_subset_union hu (Subset.refl _)),hdr,
    hav.trans hV,by linarith,fun q _ χ hq => ?_⟩
  linarith only [hk q χ hq,hr']

end
end OrientedRepair
