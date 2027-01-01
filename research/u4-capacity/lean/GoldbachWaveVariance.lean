import GoldbachWaveSector

/-!
# Uniform mean square for sharp sectors from moments and local mass control
-/

namespace WaveVariance
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ZMod WaveFourier WaveSector OrbitOdd ArcDisk

variable {q : ℕ} [NeZero q]

theorem drift (ho : Odd q) {w : DirichletCharacter ℂ q → ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (δ : ℝ) {L r : ℝ} (hl : 0 < L)
    (h : ∀ p : ℂ, ‖p‖ = 1 → slice q (fun χ => |w χ|) p (128/L) ≤ r)
    (s : ℕ) (hs : s ∈ range (WaveChord.length q.totient L)) (t : ZMod q.totient) :
    ‖shift (signal q w z δ) (s:ZMod q.totient) t‖ ≤ 2*r := by
  obtain ⟨p,v,hp,hv,he⟩ := WaveBoundary.move (δ:=δ) hz hl t hs
  refine le_trans ?_ ((add_le_add (h p hp) (h v hv)).trans_eq (by ring))
  rw [shift,signal,signal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp only [WaveSector.slice,disk,sum_filter,← sum_sub_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun χ _ => ?_)
  by_cases e : ‖χ (2:ZMod q)-z*stdAddChar (t-(s:ZMod q.totient))‖ ≤ δ ↔
      ‖χ (2:ZMod q)-z*stdAddChar t‖ ≤ δ
  · simp only [e,sub_self,abs_zero]
    split_ifs <;> positivity
  have h' := he _ (ArcKernel.norm_two ho χ) e
  have h₁ : |(if ‖χ 2-z*stdAddChar (t-(s:ZMod q.totient))‖ ≤ δ then w χ else 0) -
      (if ‖χ 2-z*stdAddChar t‖ ≤ δ then w χ else 0)| ≤ |w χ| := by
    split_ifs <;> simp
  refine h₁.trans ?_
  rcases h' with hl'|hl'
  · rw [ite_eq_left hl']
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [ite_eq_left hl']
  exact le_add_of_nonneg_left (by split <;> positivity)

theorem rms (ho : Odd q) {w : DirichletCharacter ℂ q → ℝ} {L b r : ℝ} (hl : 0 < L)
    (hm : ∀ j : ℕ, (j:ℝ) ≤ L/16 → ‖moment q w j‖ ≤ b)
    (hs : ∀ p : ℂ, ‖p‖ = 1 → slice q (fun χ => |w χ|) p (128/L) ≤ r)
    {z : ℂ} (hz : ‖z‖ = 1) (δ : ℝ) :
    ∑ t : ZMod q.totient, (slice q w (z*stdAddChar t) δ)^2 ≤
      q.totient * (b^2+(2*r)^2) := by
  let f : ZMod q.totient → ℂ := signal q w z δ
  let g : ZMod q.totient → ℂ := turn 1 z δ
  have hn (k : ZMod q.totient) (hk : (k.val:ℝ) ≤ L/16) :
      ‖ft f k‖ ≤ b*‖ft g k‖ := by
    unfold f g
    rw [multiplier ho,norm_mul]
    exact mul_le_mul_of_nonneg_right (hm _ hk) (norm_nonneg _)
  have hh (k : ZMod q.totient)
      (h : (k.val:ℝ) ≤ L/16 ∨ ((-k).val:ℝ) ≤ L/16) : ‖ft f k‖ ≤ b*‖ft g k‖ := by
    rcases h with h|h
    · exact hn k h
    have hf (t : ZMod q.totient) : conj (f t) = f t := Complex.conj_ofReal _
    have hg (t : ZMod q.totient) : conj (g t) = g t := by unfold g turn;split <;> simp
    simpa only [symmetry f hf,symmetry g hg] using hn (-k) h
  have hg (t : ZMod q.totient) : ‖g t‖ ≤ 1 := by unfold g turn;split <;> simp
  simpa only [f,signal,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    WaveSplit.estimate f g hl hg hh (drift ho hz δ hl hs)

end
end WaveVariance
