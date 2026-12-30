import GoldbachVariance

/-!
# Support-preserving rounding below the square-root tolerance
-/

namespace SmallRound
open Finset Real TwistLevels RoundTests RoundRepair RoundApply ResidueSwap SwapAveraging PairedBound
open scoped Classical
noncomputable section

theorem select {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (hg : 100000*L N ≤ root N) (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (hb' : 10000000000*mass S w*L N ≤ N) :
    ∃ V ⊆ S.filter (fun n => w n ≠ 0), |(V.card:ℝ) - mass S w| ≤ root N / 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ N →
        ‖test χ V - weighted χ S w‖ ≤ root N / 100 := by
  let B := S.filter fun x => w x ≠ 0
  have hb : B ⊆ S := filter_subset _ _
  have hz (x : ℕ) (hx : x ∈ S) (h : x ∉ B) : w x = 0 :=
    by_contra fun hh => h (mem_filter.mpr ⟨hx,hh⟩)
  have he : mass B w = mass S w := sum_subset hb hz
  let x := (N:ℝ) / 10000000000
  have hx : √x = root N / 100000 := by
    rw [show x = (N:ℝ)/(100000:ℝ)^2 by norm_num [x],Real.sqrt_div (Nat.cast_nonneg _),
      Real.sqrt_sq (by norm_num)]
    rfl
  have hm' : mass B w * L N ≤ 256*x := by
    rw [he]
    unfold x
    linarith
  obtain ⟨V,hV,hm,ht⟩ := MassRound.pick hN hl (by rw [hx]; linarith : L N ≤ √x) B w hw hm'
  have hm₁ : 520*√x ≤ root N/100 := by
    rw [hx]
    linarith [show 0 ≤ root N from Real.sqrt_nonneg _]
  rw [he] at hm
  refine ⟨V,hV,hm.trans hm₁,fun q _ χ hq => ?_⟩
  have hh : weighted χ B w = weighted χ S w := by
    refine sum_subset hb (fun x hx h => ?_)
    simp [hz x hx h]
  rw [← hh]
  exact (ht q χ hq).trans hm₁

theorem supported {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (hg : 100000*L N ≤ root N) (hn : 320000000000*ell N ≤ L N)
    {A D : Finset ℕ} (ha : A.card*L N^2 ≤ 16*ell N*N) (hd : D ⊆ original N)
    {w v : ℕ → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) (hv : ∀ x, v x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a ∈ A, w a ≠ 0 → safe N a)
    {E : ℝ} (he : root N / 100 ≤ E) (hr : ((representations N).card:ℝ) ≤ E)
    (hm : 6*E ≤ mass A w) (ht : close (Real.sqrt N) E A D w v) :
    ∃ D' A', Shape N D' A' ∧
      D' ⊆ (D.filter fun n => v n ≠ 0) ∪ representations N ∧ representations N ⊆ D' ∧
      A' ⊆ A.filter (fun a => w a ≠ 0) ∧ mass A w / 2 ≤ (D'.card:ℝ) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
        ‖test χ A' - test χ D'‖ ≤ 21*E := by
  have hsq := Real.one_le_sqrt.mpr hN
  have hx := totals hsq ht
  have hp : 0 ≤ E := (Nat.cast_nonneg _).trans hr
  have hw' : mass A w ≤ (A.card:ℝ) := by
    simpa [mass] using sum_le_sum (s:=A) (fun p _ => (hw p).2)
  have hd' : mass D v ≤ 2*A.card := by linarith [(abs_le.mp hx).1]
  have hl' : 0 < L N := by linarith
  have cut (m : ℝ) (h : m ≤ 2*A.card) : 10000000000*m*L N ≤ N := by
    apply le_of_mul_le_mul_right _ hl'
    linarith only [ha,mul_le_mul_of_nonneg_right h (sq_nonneg (L N)),
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) N)]
  obtain ⟨U,hu,h₁,h₂⟩ := select hN hl hg D v hv (cut _ hd')
  obtain ⟨V,hV,h₃,h₄⟩ := select hN hl hg A w hw (cut _ (by linarith))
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
  obtain ⟨D',A',hg,hdu,hdr,hav,hh,hk⟩ := SupportRound.correct (hu.trans ((filter_subset _ _).trans hd)) hsafe (show ((representations N).card:ℝ) ≤ 3*E
    by linarith) (by linarith : 2*(3*E) ≤ mass A w) hU (h₃.trans (by linarith)) htest
  refine ⟨D',A',hg,hdu.trans (union_subset_union hu (Subset.refl _)),hdr,
    hav.trans hV,by linarith,fun q _ χ hq => ?_⟩
  linarith only [hk q χ hq]

end
end SmallRound
