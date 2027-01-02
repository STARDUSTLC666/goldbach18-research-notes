import GoldbachCensusPairs

/-!
# A common supply at all sizes between the compulsory deletions and the budget
-/

namespace CensusReserve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusSelect CensusScale CensusScreen CensusBulk CensusLimited CensusAvoid
  CensusPairs FanFactor

def reserve (C : ℝ) (N : ℕ) (U : Finset ℕ) : Prop :=
  U ⊆ usable C N ∧ limited C N U ∧ U.card ≤ (original N).card ∧
  (budget C N:ℝ) ≤ U.card + penalty C * scale N

def possible (C : ℝ) (N k : ℕ) : Prop :=
  ∃ D A, Shape N D A ∧ Principal C N D A ∧ D.card = k

variable {C : ℝ} {N k : ℕ} {D A X U : Finset ℕ}

theorem supply (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ X ⊆ usable C N, bounded C N X →
    ∃ U, X ⊆ U ∧ reserve C N U := by
  have ha : 0 ≤ a C := by unfold a;positivity
  filter_upwards [CensusAvoid.count hc,control hc,FanSupply.supply ha,
    FanGlobal.ready (a C)] with N h ht hp hr
  intro he X hx hb
  have huv : usable C N ⊆ bulk C N := sdiff_subset
  obtain ⟨U,hx,hs,hu,hk⟩ := CensusSelect.choose (huv.trans (CensusBulk.sub C N)) hx hb
  refine ⟨U,hx,hs,ht U (hs.trans huv) hu,?_,by rw [hk];exact h he⟩
  have hi : U ⊆ FanPool.pool (a C) N :=
    (hs.trans huv).trans (sdiff_subset.trans (CensusBulk.contains hr))
  exact (card_le_card hi).trans hp.1

theorem common (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ U, reserve C N U := by
  filter_upwards [supply hc] with N h
  intro he
  have hb : bounded C N ∅ := by intro p _;simp [row]
  obtain ⟨U,_,hu⟩ := h he ∅ (empty_subset _) hb
  exact ⟨U,hu⟩

theorem test (hc : 0 ≤ C) (hl : 1 ≤ log N) (hu : reserve C N U) (hd : covers N D)
    (ha : A ⊆ U) (hk : D.card = A.card) : Shape N D A ∧ Principal C N D A := by
  have hs := assemble hd (ha.trans hu.1) hk
  exact ⟨hs,CensusLimited.principal hc hl hs (limited_sub hu.2.1 ha)⟩

theorem interval (hc : 0 ≤ C) (hl : 1 ≤ log N) (hu : reserve C N U) (hk : k ≤ U.card) :
    possible C N k ↔ (forced N).card ≤ k := by
  constructor
  · rintro ⟨D,A,hs,_,rfl⟩
    exact minimum (covers_of hs)
  intro hf
  obtain ⟨D,hd,he⟩ := fill hf (hk.trans hu.2.2.1)
  obtain ⟨A,ha,hk'⟩ := exists_subset_card_eq hk
  have hx := test hc hl hu he ha (hd.trans hk'.symm)
  exact ⟨D,A,hx.1,hx.2,hd⟩

theorem between (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ,
      (k:ℝ) + penalty C * scale N ≤ budget C N →
      (possible C N k ↔ (forced N).card ≤ k) := by
  filter_upwards [common hc,ProfileSquares.asymptotics] with N h hn
  intro he k hk
  obtain ⟨U,hu⟩ := h he
  exact interval hc hn.2.1 hu
    (Nat.cast_le (α:=ℝ) |>.mp (le_of_add_le_add_right (hk.trans hu.2.2.2)))

theorem bounds (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∀ Q, allowed N Q → (budget C N:ℝ) ≤ price C N Q + penalty C * scale N) ∧
      (∀ k, possible C N k → k ≤ budget C N + (factors N).card) := by
  filter_upwards [common hc] with N h
  intro he
  obtain ⟨U,hu⟩ := h he
  constructor
  · intro Q hq
    exact hu.2.2.2.trans (add_le_add (Nat.cast_le.mpr
      (CensusScreen.lower (alone hu.1) hu.2.1 hq)) le_rfl)
  rintro k ⟨D,A,hs,hp,rfl⟩
  exact CensusRows.cardinal hs hp.pass

end
end CensusReserve
