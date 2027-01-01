import GoldbachFanTail

/-!
# The refined bound includes every unused slot in the central range
-/

namespace FanGlobal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanRows FanPrime FanLoad

def unused (C : ℝ) (N : ℕ) (U : Finset ℕ) :=
  ∑ p ∈ window (C+1) N, (room N p - load U p)

def Ready (a : ℝ) (N : ℕ) := 0 ≤ low a N ∧ (smoothScale (a-4) N)^3 ≤ sqrt N ∧
    1 ≤ log N

theorem ready (a : ℝ) : ∀ᶠ N : ℕ in atTop, Ready a N := by
  filter_upwards [(grows a).eventually (eventually_ge_atTop 0),scale_bound (a-4),
    ProfileSquares.asymptotics] with N hl hp hn
  exact ⟨hl,hp,hn.2.1⟩

theorem defect {C : ℝ} (hc : 0 ≤ C) {N : ℕ} {D A U : Finset ℕ}
    (h : Ready (C+1) N) (hs : Shape N D A) (hu : U ⊆ A) :
    0 ≤ unused C N U ∧ (U.card:ℝ) + unused C N U =
      allowance (C+1) N + ∑ p ∈ primes (low (C+1) N), load U p := by
  constructor
  · exact sum_nonneg fun _ hp => sub_nonneg.mpr (large hs hu h.1 h.2.1 hp)
  rw [FanLoad.split hs hu h.1 (by positivity) h.2.2,unused,sum_sub_distrib]
  unfold allowance room
  ring

theorem explicit {C b : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
      ∀ U ⊆ A, 0 ≤ unused C N U ∧
        (U.card:ℝ) + unused C N U ≤ 4*b^3*(C+1)*V N+76*J N := by
  filter_upwards [ready (C+1),FanTail.small_sum hc 0,
    total (by positivity : 0 ≤ C+1) hb] with N hn hl ht
  intro D A hs hp U hu
  obtain ⟨h,h'⟩ := defect hc hn hs hu
  have hh := hl D A hs hp U hu
  rw [Nat.cast_zero,add_zero,pow_zero,mul_one] at hh
  exact ⟨h,by linarith only [hh,h',ht.2]⟩

theorem sharp {C H : ℝ} (hc : 0 ≤ C) (hh : 4*(C+1) < H) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
      ∀ U ⊆ A, 0 ≤ unused C N U ∧ (U.card:ℝ) + unused C N U ≤ H*V N := by
  obtain ⟨b,hb,hh'⟩ := narrow (b:=H) (f:=fun x => 4*x^3*(C+1)) (by fun_prop) (by simpa using hh)
  filter_upwards [explicit hc hb,FanScale.absorb hh' 76] with N hg ht
  intro D A hs hp U hu
  obtain ⟨h,h'⟩ := hg D A hs hp U hu
  exact ⟨h,h'.trans ht⟩

theorem cardinal {C H : ℝ} (hc : 0 ≤ C) (hh : 4*(C+1) < H) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (D.card:ℝ) ≤ H*V N := by
  filter_upwards [sharp hc hh] with N h
  intro D A hs ht
  obtain ⟨h₁,h₂⟩ := h D A hs (pass ht) A (Subset.refl _)
  rw [hs.2.2.1]
  linarith only [h₁,h₂]

end
end FanGlobal
