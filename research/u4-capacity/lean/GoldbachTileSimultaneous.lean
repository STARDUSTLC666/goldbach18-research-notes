import GoldbachTileAverage

/-!
# The same large prime works for every selected small modulus
-/

namespace TileSimultaneous
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileParts TileBlock TileSize TilePrimes TileCommon TileSupply TileAverage TileSpread

def bad (C : ℝ) (N : ℕ) (T : Finset Table) (f : ℕ → ℕ → ℕ) (I : Finset ℕ) :=
  I.biUnion fun q => (market N).filter fun p =>
    ¬ regular (volume C N) p T cells (paired f q)

theorem enough {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, log N ^ 2 * (volume C N:ℝ)^2 < (market N).card := by
  filter_upwards [TileVolume.size hc,prime_supply,ProfileSquares.asymptotics,RareCut.slow 6 32]
    with N hh hp hn hs
  have hl := hn.2.1
  have he := hn.2.2.1
  have h₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hn.1
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le he
  have ht : log (log N) ≤ log N := by linarith [hn.2.2.2.1]
  refine (mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)).trans_lt ?_
  apply lt_of_mul_lt_mul_right _ h₁.le
  refine lt_of_lt_of_le ?_ hp.2
  rw [cap,lt_div_iff₀ (by norm_num),lt_div_iff₀ h₂]
  have h := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (N:ℝ))
  have g := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ log N ^ 5 * sqrt N)
  linarith only [h,g,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),h₀]

variable {C : ℝ} {N : ℕ} {D A I : Finset ℕ} {T : Finset Table} {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ}

theorem count (hn : 1 ≤ N) (hm : pool N (market N)) (hs : Shape N D A)
    (ht : matched C N D A I f g T) :
    ((bad C N T f I).card:ℝ) ≤ I.card * (volume C N:ℝ)^2 := by
  have h (q : ℕ) (hq : q ∈ I) := TileParts.split hs ht hq
  have h₀ := sum_le_sum (s:=I) fun q hq =>
    TileAverage.tail hn hm (h q hq).1 (h q hq).2
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at h₀
  exact (Nat.cast_le.mpr card_biUnion_le).trans h₀

theorem available {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A →
    ∀ I : Finset ℕ, Menu N I → ∀ f g T, matched C N D A I f g T →
      ∃ p ∈ market N, OrbitBand.band N (log (log N)) p ∧
        ∀ q ∈ I, regular (volume C N) p T cells (paired f q) := by
  filter_upwards [ProfileSquares.asymptotics,prime_supply,enough hc] with N hn hp hv
  intro D A hs I hi f g T ht
  have hu : (I.card:ℝ) ≤ log N ^ 2 := hi.2.2.trans (by
    rw [sq];exact mul_le_mul_of_nonneg_left (by linarith [hn.2.2.2.1,hn.2.2.1]) (Real.log_natCast_nonneg _))
  have hh := (count hn.1 hp.1 hs ht).trans_lt
    ((mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_lt hv)
  have he : ¬market N ⊆ bad C N T f I := fun h => hh.not_ge (Nat.cast_le.mpr (card_le_card h))
  obtain ⟨p,hp',hb⟩ := Finset.not_subset.mp he
  refine ⟨p,hp',hp.1 p hp',fun q hq => ?_⟩
  exact of_not_not fun h => hb (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hp',h⟩⟩)

end
end TileSimultaneous
