import GoldbachProductLimit

/-!
# Unrestricted joint avoidance and the error for hitting one further table
-/

namespace ProductHits
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows AvoidScale PeelRows MaskCompare ExplicitCertificates

def hits (N : ℕ) (T : Finset ℕ) (K : Marks) := T \ keep N T K

theorem hits_iff {N n : ℕ} {T : Finset ℕ} {K : Marks} :
    n ∈ hits N T K ↔ n ∈ T ∧ ∃ p ∈ primes N, (p,n % p) ∈ K := by
  rw [hits,Finset.mem_sdiff,retained]
  simp only [not_and,not_forall,not_not]
  tauto

theorem mono {N : ℕ} {T U : Finset ℕ} (hi : T ⊆ U) (K : Marks) :
    hits N T K ⊆ hits N U K := fun _ hn => hits_iff.mpr
      ⟨hi (hits_iff.mp hn).1,(hits_iff.mp hn).2⟩

theorem plus (N : ℕ) (T : Finset ℕ) (J K : Marks) :
    ((hits N (keep N T J) K).card:ℝ) + (keep N T (J ∪ K)).card = (keep N T J).card := by
  have he : keep N T (J ∪ K) = keep N (keep N T J) K := by
    ext n
    simp only [retained,mem_union,not_or]
    grind
  rw [he,hits]
  exact_mod_cast card_sdiff_add_card_eq_card (show keep N (keep N T J) K ⊆ keep N T J
    from filter_subset _ _)

theorem dense :
    ∀ᶠ N : ℕ in atTop, ∀ J : Marks, 5*log (log N) < cost N J → ∀ T ⊆ range N,
    ((keep N T J).card:ℝ) ≤ 3 * SliceTail.err N := by
  filter_upwards [AvoidScale.small,ProfileSquares.asymptotics] with N h hN
  intro J hj T ht
  have hv : ProductWeights.valid (primes N) (table J) :=
    ⟨fun _ hp => (Nat.mem_primesLE.mp hp).2,fun _ _ => filter_subset _ _⟩
  have hll := hN.2.2.1
  obtain ⟨B,hb,hlo,hhi⟩ := ProductLimit.restrict hv (by linarith) hj
  let R := fun p => if p ∈ B then table J p else ∅
  have he : mass (primes N) R = mass B (table J) := by
    refine (sum_subset (f:=freq R) hb ?_).symm.trans ?_
    · intro p _ hp
      simp [freq,R,hp]
    exact sum_congr rfl fun p hp => by simp [freq,R,hp]
  have hr (p : ℕ) (_ : p ∈ primes N) : R p ⊆ range p := by
    unfold R
    split
    · exact filter_subset _ _
    exact empty_subset _
  have hs : keep N T J ⊆ left N (primes N) R 1 0 := by
    intro n hn
    obtain ⟨hn,hj⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨ht hn,Nat.modEq_one,fun p hp => ?_⟩
    unfold R
    split
    · exact hj p hp
    simp
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (h R hr (by rw [he]; linarith)
    (by rwa [he]))

end
end ProductHits
