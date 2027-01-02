import GoldbachRelayBody
import GoldbachRelayRound

/-!
# One exact lower quota, with additive error only on the tested sums
-/

namespace RelayBridge
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

open RelayBody
variable {N K : ℕ} {l B T : ℝ}

theorem integral (hn : 2 ≤ N) (hl : 0 < l) (hs : 16*l ≤ 1)
    (hf : close N K B T) : big N K (T + RelayRound.cost N l B) := by
  obtain ⟨x,hx,ht⟩ := hf
  have hi (i : ℕ) (h : i ∈ sites N) : i+i ≠ N := (mem_filter.mp h).2
  have hb (S : Finset ℕ) (h : S ⊆ sites N) :
      ∃ r : ℕ, r ≤ N ∧ ∑ i ∈ S, bonus N i = (r:ℝ) := by
    refine ⟨_,?_,RelayBody.count N S⟩
    have hu : S \ original N ⊆ range N :=
      fun _ he => mem_range.mpr (mem_Ioo.mp (mem_filter.mp (h (Finset.mem_sdiff.mp he).1)).1).2
    exact (card_le_card hu).trans_eq (card_range _)
  obtain ⟨S,hS,hm,hk,hq⟩ :=
    RelayRound.round hn hl hs hi hx.1 hx.2.1 hx.2.2.1 (scarce hx) hb
  have hv : admissible N S := ⟨hS.1.trans (filter_subset _ _),hS.2⟩
  refine ⟨_,_,get_shape hv hm,?_,?_⟩
  · rw [balance hm]
    rw [RelayBody.count] at hk
    exact_mod_cast hk
  intro z hz
  unfold total
  rw [sum_sdiff_sub_sum_sdiff,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hq z hz) (ht z hz))

theorem separate (ht : 0 < T) (h : ¬close N K B T) :
    ∃ c : ℝ, 0 < c ∧ ∃ w : Values N, PolarForm.price w ≤ c ∧
      ∀ D A, Shape N D A → K ≤ D.card → (D.card:ℝ) ≤ B →
        T < (∑ i ∈ D, poly 0 w i / c) - ∑ i ∈ A, poly 0 w i / c := by
  have hc : Convex ℝ (box N (original N) T) :=
    Convex.prod (convex_singleton _) (convex_closedBall _ _)
  have hl : IsClosed (box N (original N) T) := isClosed_singleton.prod Metric.isClosed_closedBall
  obtain ⟨f,u,v,hu,huv,hv⟩ :=
    geometric_hahn_banach_compact_closed (RelayBody.convex N K B)
      (RelayBody.compact N K B) hc hl (RelayBody.absent h)
  let p := PolarForm.price (coef f)
  have hp : 0 ≤ p := sum_nonneg fun _ _ => norm_nonneg _
  let c := p + (v-u)/T
  have he : p < c := lt_add_of_pos_right _ (div_pos (sub_pos.mpr huv) ht)
  have h₀ := hp.trans_lt he
  have hr := hv _ (PolarEdge.inside ht.le (original N) (coef f))
  rw [PolarEdge.boundary] at hr
  refine ⟨c,h₀,coef f,he.le,?_⟩
  intro D A hs hk hb
  obtain ⟨S,hS,rfl,rfl,hsize⟩ := recover hs
  rw [balance hsize] at hk hb
  have hq := hu _ (RelayBody.contains hS hsize hk hb)
  rw [on_set] at hq
  rw [← sum_div,← sum_div,← sub_div,sum_sdiff_sub_sum_sdiff,lt_div_iff₀ h₀]
  have hh : T*c = T*p + (v-u) := by unfold c;field_simp
  rw [hh]
  unfold p
  rw [eval_set,eval_set,hsize]
  rw [eval_set] at hr
  rw [eval_set,hsize] at hq
  linarith only [hr,hq]

end
end RelayBridge
