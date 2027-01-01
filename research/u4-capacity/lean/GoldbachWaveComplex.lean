import GoldbachWaveVariance

/-!
# Both signs of the Fourier coefficients control complex weights
-/

namespace WaveComplex
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ZMod WaveSector OrbitOdd ArcDisk

variable {q : ℕ} [NeZero q]
abbrev Weight (q : ℕ) := DirichletCharacter ℂ q → ℂ

def coef (q : ℕ) [NeZero q] (w : Weight q) (j : ℕ) :=
  ∑ χ ∈ oddSet q, χ (2:ZMod q)^j * w χ

def part (q : ℕ) [NeZero q] (w : Weight q) (z : ℂ) (δ : ℝ) :=
  ∑ χ ∈ disk q z δ, w χ

theorem projections {w : Weight q} {b : ℝ} (j : ℕ)
    (h₁ : ‖coef q w j‖ ≤ b) (h₂ : ‖coef q (fun χ => conj (w χ)) j‖ ≤ b) :
    ‖moment q (fun χ => (w χ).re) j‖ ≤ b ∧
    ‖moment q (fun χ => (w χ).im) j‖ ≤ b := by
  have h (u : ℂ) : (2:ℂ)*u.re = u+conj u := by
    apply Complex.ext <;> simp
    ring
  have g (u : ℂ) : (2:ℂ)*Complex.I*u.im = u-conj u := by
    apply Complex.ext <;> simp
    ring
  have he : 2*moment q (fun χ => (w χ).re) j =
      coef q w j + coef q (fun χ => conj (w χ)) j := by
    rw [moment,mul_sum,coef,coef,← sum_add_distrib]
    exact sum_congr rfl fun χ _ => by rw [mul_left_comm,h,mul_add]
  have hi : 2*Complex.I*moment q (fun χ => (w χ).im) j =
      coef q w j - coef q (fun χ => conj (w χ)) j := by
    rw [moment,mul_sum,coef,coef,← sum_sub_distrib]
    exact sum_congr rfl fun χ _ => by rw [mul_left_comm,g,mul_sub]
  have hr := (norm_add_le (coef q w j) (coef q (fun χ => conj (w χ)) j)).trans (add_le_add h₁ h₂)
  have hd := (norm_sub_le (coef q w j) (coef q (fun χ => conj (w χ)) j)).trans (add_le_add h₁ h₂)
  rw [← he,norm_mul,Complex.norm_ofNat] at hr
  rw [← hi,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one] at hd
  constructor <;> linarith only [hr,hd]

theorem rms (ho : Odd q) {w : Weight q} {L b r : ℝ} (hl : 0 < L)
    (hm : ∀ j : ℕ, (j:ℝ) ≤ L/16 → ‖coef q w j‖ ≤ b ∧
      ‖coef q (fun χ => conj (w χ)) j‖ ≤ b)
    (hs : ∀ p : ℂ, ‖p‖ = 1 → (∑ χ ∈ disk q p (128/L), ‖w χ‖) ≤ r)
    {z : ℂ} (hz : ‖z‖ = 1) (δ : ℝ) :
    ∑ t : ZMod q.totient, ‖part q w (z*stdAddChar t) δ‖^2 ≤
      2*q.totient * (b^2+(2*r)^2) := by
  have hu (a : ℂ → ℝ) (ha : ∀ x, |a x| ≤ ‖x‖)
      (hb : ∀ j : ℕ, (j:ℝ) ≤ L/16 → ‖moment q (fun χ => a (w χ)) j‖ ≤ b) :=
    WaveVariance.rms ho hl hb (fun p hp =>
      (sum_le_sum fun χ _ => ha (w χ)).trans (hs p hp)) hz δ
  have hh := add_le_add
    (hu Complex.re Complex.abs_re_le_norm (fun j hj =>
      (projections j (hm j hj).1 (hm j hj).2).1))
    (hu Complex.im Complex.abs_im_le_norm (fun j hj =>
      (projections j (hm j hj).1 (hm j hj).2).2))
  rw [← sum_add_distrib] at hh
  refine le_trans (sum_le_sum ?_) (hh.trans_eq (by ring))
  intro t _
  rw [Complex.sq_norm,Complex.normSq_apply,part,Complex.re_sum,Complex.im_sum]
  simp only [WaveSector.slice,sq,le_refl]

end
end WaveComplex
