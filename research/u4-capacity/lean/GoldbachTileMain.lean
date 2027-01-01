import GoldbachTileSample

/-!
# A common large prime and a simultaneous truncated-energy bound
-/

namespace TileMain
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSize TilePrimes TileParts TileSupply TileCommon TileLift TileAverage TileCut TileCompare TileUpper MaskCapacity OrbitOdd OrbitSquare

def Result (C : ℝ) (N p : ℕ) [NeZero p] (D A : Finset ℕ) (T : Finset Table) (G : Blocks) :=
  let m := volume C N
  let r := rows C N
  regular m p T cells G ∧
  (∑ b ∈ T, ∑ χ ∈ oddSet p, val cells G b χ ^ 2 ≤ 304*p*T.card*(m:ℝ)^2) ∧
  |unweighted p D A - total p T cells G| ≤ loss C * N * base N ∧
  (∀ S : Lists p, sparse p T r S →
    2 * (∑ b ∈ T, ∑ χ ∈ (oddSet p \ selected m r cells G S b),
      val cells G b χ) ≤ rate C * N * base N ∧
    |unweighted p D A - rest m r T cells G S| ≤ cost C * N * base N) ∧
  (∀ S : Lists p, sparse p T 1224 S →
    unweighted p D A ≤ 4896*m*(TileFixed.number m T cells G S:ℝ) +
      TileFixed.penalty C * N * base N)

theorem simultaneous {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ P : Family, RootPacking.packed C N D A P ∧
        ∀ I : Finset ℕ, Menu N I → ∀ g : ℕ → ℕ, palette N g A →
          ∃ T, matched C N D A I (lift P) g T ∧
            (TilePartition.columns T:ℝ) ≤ TileColumns.coefficient C * scale N ∧
            ∃ p ∈ market N, ∃ (_ : NeZero p), OrbitBand.band N (log (log N)) p ∧
              ∀ q ∈ I, Result C N p D A T (paired (lift P) q) := by
  filter_upwards [supply hc,TileRange.eventual hc,TileVolume.size hc,
    TileSimultaneous.available hc,TileBudget.control hc,TileColumns.size hc]
    with N h he hm hp hb hk
  intro D A hs ht
  obtain ⟨P,hP,h⟩ := h D A hs ht
  refine ⟨P,hP,?_⟩
  intro I hi g hj
  obtain ⟨T,hT⟩ := h I hi g hj
  obtain ⟨p,hp',hp,hu⟩ := hp D A hs I hi _ _ _ hT
  have hz : NeZero p := ⟨hp.1.ne_zero⟩
  have hn : p ≤ N := Nat.cast_le.mp hp.2.2.1
  have hd := hb D A hs ht
  have hw := hk D A hs ht
  have hr := he.2.2.1
  refine ⟨T,hT,TileColumns.count hr hs hw hT.1,p,hp',hz,hp,?_⟩
  intro q hq
  obtain ⟨hf,hg⟩ := TileParts.split hs hT hq
  have ha := hu q hq
  exact ⟨ha,fourth ha,bridge hs hd hn hf hg,
    fun _ hS => ⟨omitted hc he.1 hr hm.1 hs hw hp hf ha hS,
      middle hc he.1 hr hm.1 hs hw hd hp hf hg ha hS⟩,
    fun _ hS => TileFixed.recover hs hd hp.1 hn hm.1 hf hg ha hS⟩

end
end TileMain
