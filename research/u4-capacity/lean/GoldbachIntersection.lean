import GoldbachOverlap
import GoldbachAllPositive

/-!
# Threshold for two independently prescribed lists
-/

namespace TwoLists
open Finset Filter Real TwistLevels TwistStats PairedBound PairedAsymptotic
  CharacterTransfer SwapAveraging SemiprimeReduction MaskCapacity FineScale
  LaneBound MarkedSwap FixedCapacity Pinpoint ListThreshold TagBound
  SmoothTransfer SmoothWindow ClassCapacity
open scoped Classical
noncomputable section

def mix (P Q : ℕ → Finset ℕ) (N : ℕ) (D A : Finset ℕ) :=
  pureBox N D A ∧ TagCover.covers N (P N) D ∧ TagCover.covers N (Q N) A

def common (P Q : ℕ → Finset ℕ) (N : ℕ) := P N ∩ Q N

def smallProduct (P Q : ℕ → Finset ℕ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
    ((P N).card:ℝ)*(Q N).card ≤ K*L N*ell N

theorem sufficient {C : ℝ} (hc : 0 ≤ C) {P Q} (hp : legal P) (hq : legal Q)
    (hK : smallProduct P Q) (hH : thin (common P Q)) : Capacity C (mix P Q) := by
  obtain ⟨K,hk,h⟩ := hK
  obtain ⟨H,hh,hh'⟩ := hH
  have ht := coeff_pos (by positivity : 0 ≤ C+259)
  refine ⟨32*coeff (C+259)*(4*K+2*H)+4,by positivity,?_⟩
  filter_upwards [CrossCover.pair_bound hc,hp,hq,h,hh'] with N hb h₁ h₂ h₃ h₄
  intro he D A hs hu hm
  have hn := blocked hs hm.1
  exact hb he D A hs hu _ _ h₁ h₂ hm.2.1 hm.2.2 K H (h₃ he hn) (h₄ he hn)

theorem sub {C : ℝ} {P Q} (h : Capacity C (mix P Q)) :
    Capacity C (ListThreshold.family (common P Q)) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with N hn
  intro he D A hs ht hf
  have hd := enlarge (inter_subset_left (s₁:=P N) (s₂:=Q N)) hf
  have ha := enlarge (inter_subset_right (s₁:=P N) (s₂:=Q N)) hf
  exact hn he D A hs ht ⟨hf.1,hd.2.1,ha.2.2⟩

theorem exact_threshold {ε : ℝ} (hε : 0 < ε) {P Q} (hp : legal P) (hq : legal Q)
    (hK : smallProduct P Q) (hz : PsiWindow.PrimitiveLine) :
    Capacity ε (mix P Q) ↔ thin (common P Q) := by
  have h : legal (common P Q) := by
    filter_upwards [hp] with N hh
    exact fun p h' => hh p (mem_inter.mp h').1
  exact ⟨fun ht => (AllPositive.exact_threshold hε h hz).mp (sub ht),
    TwoLists.sufficient hε.le hp hq hK⟩

theorem above {ε : ℝ} (hε : 0 < ε) {P Q : ℕ → Finset ℕ} (hp : legal P)
    (hg : ∀ M : ℝ, 0 < M → ∀ᶠ N : ℕ in atTop, M*ell N < ((P N ∩ Q N).card:ℝ))
    (hz : PsiWindow.PrimitiveLine) :
    Capacity ε (mix P Q) ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  have h : legal (common P Q) := by
    filter_upwards [hp] with N hh
    exact fun p h' => hh p (mem_inter.mp h').1
  refine ⟨fun ht => (AllPositive.above hε h hg hz).mp (sub ht),fun hr => ?_⟩
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hr] with N hN
  intro he D A hs _ hm
  exact (blocked hs hm.1 (hN he)).elim

end
end TwoLists
