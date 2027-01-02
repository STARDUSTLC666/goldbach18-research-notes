import GoldbachPolarDomain

/-!
# A finite additive error bound for every character at once
-/

namespace PolarBridge
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain

def err (l : ℝ) (N K : ℕ) := (6*log N + 16*l^2*K)/l

variable {N K : ℕ} {U D : Finset ℕ} {x y : ℕ → ℝ} {l T : ℝ}

theorem combine (hl : 0 < l) {z : ℕ → ℂ} {B : ℝ}
    (ha : ∀ f ∈ parts z, l*(testSum U y f - testSum U x f) ≤ B) :
    l*‖dot U y z - dot U x z‖ ≤ 2*B := by
  have re (v : ℕ → ℝ) : (dot U v z).re = testSum U v (fun n => (z n).re) := by
    simp [dot,testSum,Complex.re_sum]
  have im (v : ℕ → ℝ) : (dot U v z).im = testSum U v (fun n => (z n).im) := by
    simp [dot,testSum,Complex.im_sum]
  have aux (f : ℕ → ℝ) (hp : f ∈ parts z) (hn : (fun n => -f n) ∈ parts z) :
      l*|testSum U y f - testSum U x f| ≤ B := by
    have e (v : ℕ → ℝ) : testSum U v (fun n => -f n) = -testSum U v f := by
      simp [testSum]
    have hb := ha _ hn
    rw [e,e] at hb
    rw [← abs_of_pos hl,← abs_mul]
    exact abs_le.mpr ⟨by linarith only [hb],ha _ hp⟩
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hl.le).trans ?_
  rw [Complex.sub_re,Complex.sub_im,re,re,im,im,mul_add,two_mul]
  exact add_le_add (aux _ (by simp [parts]) (by simp [parts]))
    (aux _ (by simp [parts]) (by simp [parts]))

theorem simultaneous (hn : 2 ≤ N) (hl : 0 < l) (hs : 16*l ≤ 1)
    (ha : ∀ k ∈ U, k+k ≠ N) (h : Valid N U x) (hw : weight U x = K) :
    ∃ A, Legal N U A ∧ A.card = K ∧ ∀ z ∈ bank N, ‖total A z - dot U x z‖ ≤ err l N K := by
  obtain ⟨y,hy,hk,hi,hq⟩ := PolarRound.realize (F:=probes N) hl hs
    (fun _ h => PolarFamily.limit h) ha h hw
  refine ⟨picked U y,⟨filter_subset _ _,PolarRound.separate hy⟩,
    Nat.cast_injective (R:=ℝ) ((PolarRound.size hi).symm.trans hk),?_⟩
  intro z hz
  have he : total (picked U y) z = dot U y z := by
    unfold total dot picked
    rw [sum_filter]
    refine sum_congr rfl fun i hu => ?_
    rcases hi i hu with h|h <;> simp [h]
  have ht (f : ℕ → ℝ) (hf : f ∈ parts z) := hq f (mem_biUnion.mpr ⟨z,hz,hf⟩)
  have hp : 0 < ((probes N).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_biUnion.mpr ⟨z,hz,mem_insert_self _ _⟩⟩)
  have hc : log (probes N).card ≤ 3*log N := by
    have hu : (probes N).card ≤ N^3 := by
      calc
        _ ≤ 4*N := PolarFamily.count N
        _ ≤ N^2*N := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
    have ht' := log_le_log hp (Nat.cast_le.mpr hu)
    rw [Nat.cast_pow,Real.log_pow] at ht'
    norm_num at ht'
    exact ht'
  rw [he,err,le_div_iff₀ hl,mul_comm]
  exact (combine hl ht).trans (by linarith only [hc])

theorem round (hn : 2 ≤ N) (hl : 0 < l) (hs : 16*l ≤ 1)
    (hd : ready N D) (hw : Fractional N D T) :
    ∃ A, Shape N D A ∧ ∀ z ∈ bank N,
      ‖total A z - total D z‖ ≤ T + err l N D.card := by
  obtain ⟨x,hx,hk,ht⟩ := hw
  obtain ⟨A,ha,he,h⟩ := simultaneous hn hl hs (proper N D) hx hk
  refine ⟨A,assemble hd ha he,fun z hz => ?_⟩
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h z hz) (ht z hz))

end
end PolarBridge
