import GoldbachTileFloor

/-!
# Simultaneous lower bounds for all but a controlled set of primes in the target interval
-/

namespace TileDensity
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts TilePrimes TileSupply TileCommon TileLift TileFloor TileAverage TileCut TileFixed TileSpread

def exceptions (C : ℝ) (N : ℕ) (I : Finset ℕ) (T : Finset Table) (f : ℕ → ℕ → ℕ) :=
  I.biUnion fun q => exceptional (market N) (volume C N) T cells (paired f q)

variable {C : ℝ} {N : ℕ} {D A I : Finset ℕ} {T : Finset Table}
  {g : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

theorem bound (hn : 2 ≤ N) (hp : pool N (market N)) (hs : Shape N D A)
    (ht : matched C N D A I f g T) :
    ((exceptions C N I T f).card:ℝ) ≤ I.card * (97*(volume C N:ℝ)^2) := by
  have h (q : ℕ) (hq : q ∈ I) := TileParts.split hs ht hq
  have hv := sum_le_sum (s:=I) fun q hq =>
    TileFloor.bound hn hp (h q hq).1 (h q hq).2
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at hv
  exact (Nat.cast_le.mpr card_biUnion_le).trans hv

theorem simultaneous {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A I : Finset ℕ, Shape N D A → Menu N I →
      ∀ f g T, matched C N D A I f g T →
        ((exceptions C N I T f).card:ℝ) ≤ I.card * (97*(volume C N:ℝ)^2) ∧
        (market N \ exceptions C N I T f).Nonempty ∧
        ∀ p ∈ market N \ exceptions C N I T f, ∀ (_ : NeZero p),
          OrbitBand.band N (log (log N)) p ∧
          ∀ q ∈ I, regular (volume C N) p T cells (paired f q) ∧
          ∀ S : Lists p, TileCut.sparse p T 1224 S →
            (p:ℝ)*T.card ≤ 4896*(number (volume C N) T cells (paired f q) S:ℝ) := by
  filter_upwards [ProfileSquares.asymptotics,prime_supply,TileVolume.size hc,
    TileSimultaneous.enough hc,eventually_ge_atTop 4] with N hn hp hm hv h₀
  intro D A I hs hi f g T ht
  have h := bound (by omega) hp.1 hs ht
  have he : 97*log (log N) ≤ log N := by linarith [hn.2.2.2.1,hn.2.2.1]
  have hl := Real.log_natCast_nonneg N
  have hu : (I.card:ℝ)*97 ≤ log N ^ 2 := by
    linarith only [hi.2.2,mul_le_mul_of_nonneg_left he hl]
  have ha : ((exceptions C N I T f).card:ℝ) < (market N).card := by
    linarith only [h,hv,mul_le_mul_of_nonneg_right hu (sq_nonneg (volume C N:ℝ))]
  refine ⟨h,?_,?_⟩
  · obtain ⟨p,h₁,h₂⟩ := Finset.not_subset.mp
      (show ¬market N ⊆ exceptions C N I T f from
        fun hh => ha.not_ge (Nat.cast_le.mpr (card_le_card hh)))
    exact ⟨p,mem_sdiff.mpr ⟨h₁,h₂⟩⟩
  · intro p hpp hz
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hpp
    refine ⟨hp.1 p h₁,fun q hq => ?_⟩
    obtain ⟨hf,hg⟩ := TileParts.split hs ht hq
    exact population h₀ hp.1 h₁ hs hf hg hm.1 fun hh =>
      h₂ (mem_biUnion.mpr ⟨q,hq,hh⟩)

end
end TileDensity
