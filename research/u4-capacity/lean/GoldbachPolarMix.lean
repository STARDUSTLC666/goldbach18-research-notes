import GoldbachPolarReduction

/-!
# Signed real character tests dominate any normalized polynomial
-/

namespace PolarMix
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction

def atoms (N : ℕ) : Finset (ℕ → ℝ) := insert 0 (probes N)

def mixture (N : ℕ) (h : ℕ → ℝ) :=
  (∀ k, |h k| ≤ 1) ∧ ∀ y : ℕ → ℝ,
    ∃ f ∈ atoms N, testSum (range N) y f ≤ testSum (range N) y h

variable {N : ℕ} {c : ℝ}

theorem bounded {f : ℕ → ℝ} (hf : f ∈ atoms N) (k : ℕ) : |f k| ≤ 1 := by
  rcases mem_insert.mp hf with h|h
  · simp [h]
  exact PolarFamily.limit h k

theorem control (y : ℕ → ℝ) {r : ℝ}
    (h : ∀ f ∈ atoms N, r ≤ testSum (range N) y f) (i : Coord N) :
    ‖dot (range N) y i.val‖ ≤ -2*r := by
  let z := dot (range N) y i.val
  have aux (f : ℕ → ℝ) (hf : f ∈ parts i.val) : r ≤ testSum (range N) y f :=
    h _ (mem_insert_of_mem (mem_biUnion.mpr ⟨_,i.property,hf⟩))
  have hr : |z.re| ≤ -r := by
    have h₁ := aux (fun k => (i.val k).re) (by simp [parts])
    have h₂ := aux (fun k => -(i.val k).re) (by simp [parts])
    simp only [testSum,mul_neg,sum_neg_distrib] at h₁ h₂
    simp [z,dot,Complex.re_sum]
    exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hi : |z.im| ≤ -r := by
    have h₁ := aux (fun k => (i.val k).im) (by simp [parts])
    have h₂ := aux (fun k => -(i.val k).im) (by simp [parts])
    simp only [testSum,mul_neg,sum_neg_distrib] at h₁ h₂
    simp [z,dot,Complex.im_sum]
    exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hr,hi])

theorem atom_bound (i : Coord N) (k : ℕ) : ‖i.val k‖ ≤ 1 := by
  obtain ⟨q,hq,χ,he⟩ := PolarFamily.extract i.property
  have : NeZero q := ⟨Nat.ne_of_gt (RootLengths.valid hq).1⟩
  rw [← he]
  exact χ.norm_le_one _

theorem normalized (w : Values N) (hc : 0 < c) (hp : 2*PolarForm.price w ≤ c) :
    mixture N (fun k => poly 0 w k / c) := by
  constructor
  · intro k
    have he : |poly 0 w k| ≤ PolarForm.price w := by
      simp only [poly,form,mark,zero_mul,zero_add]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) (atom_bound i k)
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    linarith only [hp,hc,he]
  intro y
  obtain ⟨f,hf,hm⟩ := Finset.exists_min_image (atoms N) (testSum (range N) y)
    ⟨0,mem_insert_self _ _⟩
  refine ⟨f,hf,?_⟩
  let r := testSum (range N) y f
  have hr : r ≤ 0 := by simpa [testSum,r] using hm 0 (mem_insert_self _ _)
  have hb (i : Coord N) : 2*r*‖w i‖ ≤ (conj (w i)*dot (range N) y i.val).re := by
    have ht := PolarEdge.charge (z:=w i) (a:=-dot (range N) y i.val) (T:=-2*r)
      (by rw [norm_neg];exact control y hm i)
    rw [mul_neg,Complex.neg_re] at ht
    linarith only [ht]
  have hz : testSum (range N) y (fun k => poly 0 w k / c) =
      testSum (range N) y (poly 0 w) / c := by simp [testSum,mul_div_assoc,sum_div]
  rw [hz,le_div_iff₀ hc,eval_relaxed,zero_mul,zero_add]
  have hv := mul_le_mul_of_nonpos_left hp hr
  unfold PolarForm.price at hv
  rw [← mul_assoc,mul_sum] at hv
  exact hv.trans (sum_le_sum fun i _ => by rw [mul_comm r];exact hb i)

end
end PolarMix
