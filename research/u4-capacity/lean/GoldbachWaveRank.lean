import GoldbachWaveStable

/-!
# Independence and numerical stability for the sharp-sector character matrix
-/

namespace WaveRank
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveClean WavePrune WaveExact WaveStable ArcDisk

variable {q H : ℕ} [NeZero q] {S : Finset ℕ} {z : ℂ} {δ : ℝ}

def columns (q : ℕ) [NeZero q] (S : Finset ℕ) (z : ℂ) (δ : ℝ)
    (x : ↥S) (χ : ↥(disk q z δ)) := χ.val (x.val:ZMod q)

def dimension (q : ℕ) [NeZero q] (S : Finset ℕ) (z : ℂ) (δ : ℝ) :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range (columns q S z δ)))

theorem upper (q : ℕ) [NeZero q] (S : Finset ℕ) (z : ℂ) (δ : ℝ) :
    dimension q S z δ ≤ S.card :=
  (finrank_range_le_card (R:=ℂ) (columns q S z δ)).trans_eq (Fintype.card_coe _)

theorem mono {U : Finset ℕ} (h : S ⊆ U) :
    dimension q S z δ ≤ dimension q U z δ := by
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h x.property⟩,rfl⟩

theorem independent (h : Clean q (2*H) S) (ho : Odd q) (hz : ‖z‖ = 1) (hd : 0 < δ)
    (hh : 4 ≤ H*δ) (hg : H*δ ≤ 5) :
    LinearIndependent ℂ (columns q S z δ) := by
  rw [Fintype.linearIndependent_iff]
  intro a hsum x
  let b := fun u : ℕ => if hu : u ∈ S then a ⟨u,hu⟩ else 0
  have he (χ : DirichletCharacter ℂ q) (hχ : χ ∈ disk q z δ) :
      OrbitPhase.coef b χ S = 0 := by
    let e : (↥(disk q z δ) → ℂ) →+ ℂ := Pi.evalAddMonoidHom _ ⟨χ,hχ⟩
    have hu := congrArg e hsum
    rw [map_sum,map_zero] at hu
    rw [OrbitPhase.coef,← sum_coe_sort]
    refine Eq.trans ?_ hu
    refine sum_congr rfl fun y _ => ?_
    change b y.val * χ (y.val:ZMod q) = a y * χ (y.val:ZMod q)
    simp [b,y.property]
  have hi : WaveStable.energy q S b z δ = 0 :=
    sum_eq_zero fun χ hχ => by simp [WaveExact.mass,he χ hχ]
  have hl := WaveStable.lower h ho hz hd hh hg b
  rw [hi,mul_zero,mainTerm] at hl
  have hq : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hf : (∑ u ∈ S, ‖b u‖^2) ≤ 0 := by
    by_contra! ht
    exact (not_lt.mpr hl) (mul_pos hd (mul_pos hq ht))
  have hv := (sum_eq_zero_iff_of_nonneg (s:=S) (f:=fun u => ‖b u‖^2)
    (fun u _ => sq_nonneg _)).mp (le_antisymm hf (sum_nonneg fun _ _ => sq_nonneg _))
  simpa [b,x.property] using hv x.val x.property

theorem full (h : Clean q (2*H) S) (ho : Odd q) (hz : ‖z‖ = 1) (hd : 0 < δ)
    (hh : 4 ≤ H*δ) (hg : H*δ ≤ 5) :
    dimension q S z δ = S.card :=
  (finrank_span_eq_card (independent h ho hz hd hh hg)).trans (Fintype.card_coe _)

end
end WaveRank
