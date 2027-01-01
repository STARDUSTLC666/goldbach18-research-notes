import GoldbachFanTable

/-!
# The common comparison set of ordered products of two primes
-/

namespace FanPool
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanRows FanLoad FanGlobal

def pool (a : ℝ) (N : ℕ) := core (a-4) N (Icc 2 N)
def product (e : (_ : ℕ) × ℕ) := e.1*e.2
def choices (a : ℝ) (N : ℕ) (Y : ℕ → Finset ℕ) := (window a N).sigma Y

variable {a C : ℝ} {N x : ℕ} {D A : Finset ℕ}

theorem props (h : x ∈ pool a N) :
    2 ≤ x ∧ x ≤ N ∧ ¬x.Prime ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p*q = x ∧ low a N < p ∧ (q:ℝ) < high a N := by
  obtain ⟨hx,p,q,hp,hq,hl,he,hu,hv⟩ := mem_core.mp h
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  exact ⟨h₁,h₂,he ▸ Nat.not_prime_mul hp.ne_one hq.ne_one,p,q,hp,hq,hl,he,hu,hv⟩

theorem size (h : 0 ≤ low a N) : ((pool a N).card:ℝ) ≤ allowance a N := by
  let P := choices a N (fun p => primes (N/(p:ℝ)))
  have hs : pool a N ⊆ P.image product := by
    intro x hx
    obtain ⟨_,hn,_,p,q,hp,hq,hpq,he,h₀,_⟩ := props hx
    have hu : (p:ℝ) ≤ sqrt N := le_sqrt_of_sq_le (by
      exact_mod_cast (show p^2 ≤ N by rw [sq]; exact (Nat.mul_le_mul_left p hpq).trans (he.trans_le hn)))
    refine mem_image.mpr ⟨⟨p,q⟩,mem_sigma.mpr ⟨(mem_band h (sqrt_nonneg _)).mpr ⟨h₀,hu,hp⟩,
      (mem_primes (by positivity)).mpr ⟨?_,hq⟩⟩,he⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hp.pos),mul_comm]
    exact_mod_cast he.trans_le hn
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans_eq ?_
  rw [show P = (window a N).sigma (fun p => primes ((N:ℝ)/p)) by rfl,card_sigma,Nat.cast_sum]
  rfl

theorem outside {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
      ((A \ pool (C+2) N).card:ℝ) * log N ≤ 12*J N := by
  filter_upwards [ready (C+2),FanTail.small_sum hc 1] with N h hn
  intro D A hs ht
  have hp := hn D A hs ht A (Subset.refl _)
  rw [Nat.cast_one,show C+1+1 = C+2 by ring,pow_one,part] at hp
  have hu : A \ pool (C+2) N ⊆ A.filter (fun x => x.minFac ∈ primes (low (C+2) N)) := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    obtain ⟨ha,hb,hc⟩ := hs.2.1 _ hx
    refine mem_filter.mpr ⟨hx,(mem_primes h.1).mpr ⟨le_of_not_gt (fun he => ?_),
      Nat.minFac_prime (by omega)⟩⟩
    exact hh (mem_core.mpr ⟨mem_Icc.mpr ⟨ha,hb.le⟩,central_of_large_minFac ha hb hc h.2.1 he⟩)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu))
    (log_natCast_nonneg _)).trans hp

end
end FanPool
