import GoldbachOrbitFilter
import GoldbachFreeTarget

/-!
# Local costs for the two signs, including odd shifts and the degenerate shift
-/

namespace OrbitRules
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PrimeFamilies FreeTarget ClassParameters OrbitFilter EulerBounds
  ExplicitCertificates FactorLoss

def rule (t : ℕ) (b : Bool) : Rule :=
  ⟨fun _ => 0,fun p => residue t p b,by simp [residue,Nat.ModEq]⟩

theorem cost {t : ℕ} (ht : 1 ≤ t) (b : Bool) (N : ℕ) :
    (rule t b).cost N ≤ 2 * P t := by
  refine le_trans (b:=P (2*t)) ?_ ?_
  · apply ClassParameters.mono (good.factors _)
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have hq := (Nat.mem_primesLE.mp hp).2
    exact Nat.mem_primeFactors.mpr ⟨hq,OrbitFilter.divides hq (b:=b) hh,by omega⟩
  · have h := OrbitEuler.cost (m:=2) (j:=t) (by decide) ht
    rw [show Nat.totient 2 = 1 by decide,Nat.cast_one,one_mul,mul_comm t 2] at h
    push_cast at h
    exact h

theorem crude :
    ∀ᶠ N : ℕ in atTop, ∀ f : Rule, f.cost N ≤ 32 * log N := by
  filter_upwards [ProfileSquares.asymptotics,
    tendsto_natCast_atTop_atTop.eventually FactorLoss.logsum_le] with N hn hh
  intro f
  have he : cutoff N ≤ N := by
    have hh : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
    exact Nat.floor_le_of_le (by
      apply (le_log_iff_exp_le hh).mp
      linarith only [hn.2.1])
  have hb : f.bad (cutoff N) ⊆ PrimeBand.primes N := by
    rw [PrimeBand.primes,Nat.floor_natCast]
    intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hl.trans he,hp'⟩
  have hw : W (f.bad (cutoff N)) ≤ W (PrimeBand.primes N) :=
    sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ =>
      div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  have hg : good (f.bad (cutoff N)) :=
    fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  exact (LogWindow.euler hg).trans (by linarith only [hw,hh,hn.2.1])

end
end OrbitRules
