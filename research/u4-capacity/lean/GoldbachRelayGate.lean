import GoldbachRelayTail
import GoldbachRelayBridge

/-!
# A single subfamily for the entire attainable range of deletion counts
-/

namespace RelayGate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

open RelayBody

def basic (N : ℕ) : Finset (ℕ → ℂ) :=
  (RootLengths.moduli N).image (fun q n => (1 : DirichletCharacter ℂ q) (n : ZMod q))

def Passes (I : Finset (ℕ → ℂ)) (T : ℝ) (D A : Finset ℕ) :=
  ∀ z ∈ I, ‖total A z - total D z‖ ≤ T

def Covers (N : ℕ) (T E : ℝ) (I : Finset (ℕ → ℂ)) :=
  ∀ D A, Shape N D A → Passes I T D A → big N D.card (T+E)

def Budget (N m : ℕ) (I : Finset (ℕ → ℂ)) :=
  basic N ⊆ I ∧ I ⊆ bank N ∧ (I \ basic N).card ≤ m

variable {N K m : ℕ} {d l B T E C : ℝ} {I : Finset (ℕ → ℂ)} {D A : Finset ℕ}

theorem basic_in (N : ℕ) : basic N ⊆ bank N := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  have : NeZero q := ⟨Nat.ne_of_gt (RootLengths.valid hq).1⟩
  exact belongs 1 (RootLengths.valid hq).2

theorem size (h : Budget N m I) : I.card ≤ ⌊sqrt N⌋₊ + m := by
  have hb : (basic N).card ≤ ⌊sqrt N⌋₊ := card_image_le.trans_eq (RootLengths.size N)
  have he := card_sdiff_add_card_eq_card h.1
  have hi := h.2.2
  omega

theorem principal (hp : basic N ⊆ I) (ht : Passes I (tolerance C N) D A) :
    FanFactor.Principal C N D A := by
  intro q hq hv
  exact ht _ (hp (mem_image.mpr ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hv⟩,rfl⟩))

theorem full : Passes (bank N) (tolerance C N) D A ↔ Tests C N D A := by
  constructor
  · exact fun ht _ _ χ hq => ht _ (belongs χ hq)
  intro ht z hz
  obtain ⟨q,hq,χ,rfl⟩ := extract hz
  have : NeZero q := ⟨Nat.ne_of_gt (RootLengths.valid hq).1⟩
  exact ht q χ (RootLengths.valid hq).2

theorem monotone (h : big N K T) (ht : T ≤ E) : big N K E := by
  obtain ⟨D,A,hs,hk,hv⟩ := h
  exact ⟨D,A,hs,hk,fun z hz => (hv z hz).trans ht⟩

theorem reject (hn : 2 ≤ N) (hL : 0 < log N) (hp : 1 ≤ log (log N))
    (hb : FanScale.J N ≤ B) (hm : log (log N) ≤ d^2*m)
    (hd : 0 < d) (hd' : 2*d ≤ 1) (hl : 0 < l) (hl' : 16*l ≤ 1)
    (ht : 0 < T) (he : 16*B*d + RelayRound.cost N l B ≤ E)
    (hnone : ¬big N K (T+E)) :
    ∃ I, Budget N m I ∧ ∀ D A, Shape N D A → (D.card:ℝ) ≤ B →
      Passes I T D A → D.card < K := by
  have hB : 0 ≤ B := (by unfold FanScale.J;positivity : 0 ≤ FanScale.J N).trans hb
  have hw : ¬close N K B (T+16*B*d) := by
    intro hh
    exact hnone (monotone (RelayBridge.integral hn hl hl' hh) (by linarith only [he]))
  obtain ⟨c,hc,w,hc',ha⟩ := RelayBridge.separate (by positivity : 0 < T+16*B*d) hw
  obtain ⟨J,hJ,hq⟩ := RelayTail.select hL hp hb hm hd hd' (RelaySample.normalized hn w hc hc')
  let R := J.image Subtype.val
  have hi : R ⊆ bank N := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact i.property
  refine ⟨basic N ∪ R,⟨subset_union_left,union_subset (basic_in N) hi,?_⟩,?_⟩
  · have hh : (basic N ∪ R) \ basic N ⊆ R :=
      fun _ h => (mem_union.mp (Finset.mem_sdiff.mp h).1).resolve_left (Finset.mem_sdiff.mp h).2
    exact (card_le_card hh).trans (card_image_le.trans hJ)
  intro D A hs hk htest
  by_contra! h
  apply (ha D A hs h hk).not_ge
  apply hq D A hs hk T
  intro i hij
  rw [norm_sub_rev]
  exact htest _ (mem_union_right _ (mem_image.mpr ⟨i,hij,rfl⟩))

theorem finite (hn : 2 ≤ N) (hL : 0 < log N) (hp : 1 ≤ log (log N))
    (hb : FanScale.J N ≤ B) (hm : log (log N) ≤ d^2*m)
    (hd : 0 < d) (hd' : 2*d ≤ 1) (hl : 0 < l) (hl' : 16*l ≤ 1)
    (ht : 0 < tolerance C N) (he : 16*B*d + RelayRound.cost N l B ≤ E)
    (bound : ∀ D A, Shape N D A → FanFactor.Principal C N D A → (D.card:ℝ) ≤ B) :
    ∃ I, Budget N m I ∧ Covers N (tolerance C N) E I := by
  have hx : ∃ K, ¬big N K (tolerance C N+E) := by
    refine ⟨N+1,?_⟩
    rintro ⟨D,A,hs,hk,_⟩
    exact (Nat.not_succ_le_self N) (hk.trans (PolarCoarse.room (PolarDomain.split hs).1))
  obtain ⟨I,hi,h⟩ := reject hn hL hp hb hm hd hd' hl hl' ht he (Nat.find_spec hx)
  refine ⟨I,hi,?_⟩
  intro D A hs hv
  have hk := h D A hs (bound _ _ hs (principal hi.1 hv)) hv
  exact not_not.mp (Nat.find_min hx hk)

end
end RelayGate
