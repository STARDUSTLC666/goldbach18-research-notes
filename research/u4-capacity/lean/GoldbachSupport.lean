import GoldbachInverse

/-!
# Keep the support through rounding and cardinality repair

The original support is needed on both sides. The only permitted new deletions
are the primes that already participate in a representation of the target.
-/

namespace SupportRound
open Finset Real RoundTests RoundRepair RoundApply ResidueSwap SwapAveraging PairedBound
open scoped Classical
noncomputable section

theorem correct {N : ℕ} {U V : Finset ℕ} {M E : ℝ} (hu : U ⊆ original N)
    (hv : ∀ a ∈ V, safe N a) (hr : ((representations N).card:ℝ) ≤ E)
    (hm : 2*E ≤ M) (h₁ : |(U.card:ℝ)-M| ≤ E) (h₂ : |(V.card:ℝ)-M| ≤ E)
    (ht : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
      ‖test χ V - test χ U‖ ≤ E) :
    ∃ D A, Shape N D A ∧ D ⊆ U ∪ representations N ∧ representations N ⊆ D ∧ A ⊆ V ∧
      M-E ≤ (D.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A - test χ D‖ ≤ 7*E := by
  let R := representations N
  let S := U ∪ R
  have hs : R ⊆ S := subset_union_right
  have hsub : U ⊆ S := subset_union_left
  have h₃ : (U.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hsub)
  have h₄ : (S.card:ℝ) ≤ (U.card:ℝ) + R.card := by exact_mod_cast card_union_le U R
  have hr' : (R.card:ℝ) ≤ E := hr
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
  have hS : S ⊆ original N := union_subset hu (filter_subset _ _)
  refine ⟨D,A,shape (hD.trans hS) (fun a h => hv a (hA h)) (heD.trans heA.symm) hrD,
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
  linarith only [hV,hU,hD',h₀,h₅,h₆,ht q χ hq,h₄,hr',ha,hb,hlk]


theorem select {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ Real.log N)
    (S : Finset ℕ) (hs : S.card ≤ N) (w : ℕ → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) :
    ∃ V ⊆ S.filter (fun n => w n ≠ 0), |(V.card:ℝ) - mass S w| ≤ margin N ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ N →
        ‖test χ V - weighted χ S w‖ ≤ margin N := by
  let B := S.filter fun x => w x ≠ 0
  have hb : B ⊆ S := filter_subset _ _
  have hz (x : ℕ) (hx : x ∈ S) (h : x ∉ B) : w x = 0 :=
    by_contra fun hh => h (mem_filter.mpr ⟨hx,hh⟩)
  have he : mass B w = mass S w := sum_subset hb hz
  obtain ⟨V,hV,hm,ht⟩ := pick hN hl B ((card_le_card hb).trans hs) w hw
  rw [he] at hm
  refine ⟨V,hV,hm,fun q _ χ hq => ?_⟩
  have hh : weighted χ B w = weighted χ S w := by
    refine sum_subset hb (fun x hx h => ?_)
    simp [hz x hx h]
  rw [← hh]
  exact ht q χ hq

theorem supported {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ Real.log N)
    {A D : Finset ℕ} (ha : A ⊆ range N) (hd : D ⊆ original N)
    {w v : ℕ → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hv : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a ∈ A, w a ≠ 0 → safe N a)
    {E : ℝ} (he : margin N ≤ E) (hr : ((representations N).card:ℝ) ≤ E)
    (hm : 6*E ≤ mass A w) (ht : close (Real.sqrt N) E A D w v) :
    ∃ D' A', Shape N D' A' ∧
      D' ⊆ (D.filter fun n => v n ≠ 0) ∪ representations N ∧ representations N ⊆ D' ∧
      A' ⊆ A.filter (fun a => w a ≠ 0) ∧ mass A w / 2 ≤ (D'.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A' - test χ D'‖ ≤ 21*E := by
  have hsq := Real.one_le_sqrt.mpr hN
  have hd' : D ⊆ range N :=
    fun _ h => mem_range.mpr (mem_Ioo.mp (mem_filter.mp (hd h)).1).2
  obtain ⟨U,hu,h₁,h₂⟩ := select hN hl D (by simpa using card_le_card hd') v hv
  obtain ⟨V,hV,h₃,h₄⟩ := select hN hl A (by simpa using card_le_card ha) w hw
  have hx := totals hsq ht
  have hp : 0 ≤ E := (Nat.cast_nonneg _).trans hr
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
  obtain ⟨D',A',hg,hdu,hdr,hav,hh,hk⟩ := correct (hu.trans ((filter_subset _ _).trans hd)) hsafe (show ((representations N).card:ℝ) ≤ 3*E
    by linarith) (by linarith : 2*(3*E) ≤ mass A w) hU (h₃.trans (by linarith)) htest
  refine ⟨D',A',hg,hdu.trans (union_subset_union hu (Subset.refl _)),hdr,
    hav.trans hV,by linarith,fun q _ χ hq => ?_⟩
  linarith only [hk q χ hq]


end
end SupportRound
