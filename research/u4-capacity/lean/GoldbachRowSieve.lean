import GoldbachRowBridge

/-!
# A single excess bound for all moduli up to the square of the level
-/

namespace RowSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeTarget FreeSieve FreeMain FreeRows RowRare PairedAsymptotic
open MarkedUniform (levelZ)

theorem first {N m r : ℕ} (hz : 1 ≤ levelZ N) {S : Finset ℕ} {f : Rule}
    (a : Model (levelZ N) f) :
    ((cell N m S r f).card:ℝ) ≤ ∑ n ∈ S, rowWeight r m (a.kern hz) n := by
  have h (n : ℕ) (hn : n ∈ cell N m S r f) : (1:ℝ) = rowWeight r m (a.kern hz) n := by
    obtain ⟨_,hr,hf⟩ := mem_filter.mp hn
    rw [rowWeight,ite_eq_left hr,a.pass hz hf]
  have ht := (sum_congr rfl h).trans_le (sum_le_sum_of_subset_of_nonneg
    (show cell N m S r f ⊆ S from filter_subset _ _) (fun _ _ _ => nn _ _ _ _))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using ht

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∀ I ⊆ mods N,
    ∀ r : ℕ → ℕ, ∀ f : ℕ → Rule,
      ∑ m ∈ I, score C N m S (r m) (f m) ≤ 10*SliceTail.err N := by
  filter_upwards [FreeTarget.energy,ClassParameters.levels,ProfileSquares.asymptotics,
    RowBridge.tail hc,RowBridge.payment hc,FreeMain.per_row hc] with N he hv h ho hp hw
  intro D A hs ht S hS I hi r f
  have hz := hv.1
  have hx := (one_le_pow₀ hz).trans hv.2.1
  have hl := h.2.1
  let a := fun m => Classical.choice (realise he.1 (f m))
  let F := fun m => rowWeight (r m) m ((a m).kern hz)
  let B := core (C+264) N A
  have hb : B ⊆ A := fun _ hn => (mem_core.mp hn).1
  have hcost (m : ℕ) (hm : m ∈ I) : score C N m S (r m) (f m) ≤
      (∑ n ∈ outside C N A, F m n) + 4*(level N:ℝ)^4*(tolerance C N+1) +
        sqrt N*((levelZ N ^ 2:ℕ):ℝ)^4 := by
    have hm' := mem_Icc.mp (hi hm)
    have h₁ : ((cell N m S (r m) (f m)).card:ℝ) ≤
        (∑ n ∈ A, F m n) + 4*(level N:ℝ)^4*(tolerance C N+1) := by
      refine (first hz (a m)).trans ?_
      rcases hS with hS|hS
      · refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => nn _ _ _ _)).trans ?_
        exact sub_le_iff_le_add'.mp (RowBridge.transfer hc h.1 hl hz hv.2.1 hs ht (hi hm) (r m) (a m))
      · have hpos : 0 ≤ tolerance C N := by
          have := zero_le_one.trans hl
          unfold tolerance
          positivity
        exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => nn _ _ _ _)).trans
          (le_add_of_nonneg_right (by positivity))
    have h₂ : (∑ n ∈ B, F m n) ≤ charge C N m (f m) + sqrt N*((levelZ N ^ 2:ℕ):ℝ)^4 :=
      hw hz m hm'.1 (hm'.2.trans (pow_le_pow_right₀ hx (by decide : 2 ≤ 3))) A
        (fun n hn => (hs.2.1 n hn).2.1) (r m) (f m) (a m)
    have h₃ : (∑ n ∈ outside C N A, F m n) + (∑ n ∈ B, F m n) = ∑ n ∈ A, F m n :=
      sum_sdiff hb
    unfold score
    linarith only [h₁,h₂,h₃]
  have h₁ : (∑ m ∈ I, ∑ n ∈ outside C N A, F m n) ≤ SliceTail.err N :=
    ho hz D A hs ht I hi r f a
  have h₂ := hp I hi
  have h₃ : I.card ≤ level N ^ 3 := by
    have ht := card_le_card hi
    rw [mods,Nat.card_Icc,Nat.add_sub_cancel] at ht
    exact ht.trans (pow_le_pow_right₀ hx (by decide))
  have h₄ := FreeMain.overhead h.1 hl h₃ hv.2.1 hv.2.2.1
  have h₅ : unitError N ≤ SliceTail.err N := by
    have := zero_lt_one.trans_le hl
    unfold unitError SliceTail.err
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hl (by decide))
  refine (sum_le_sum hcost).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [sum_const,nsmul_eq_mul]
  rw [sum_const,nsmul_eq_mul] at h₂
  linarith only [h₁,h₂,h₄,h₅]

theorem maximum (C : ℝ) (N : ℕ) (S : Finset ℕ) (m : ℕ) :
    ∃ r f, ∀ v ∈ range m, ∀ g, score C N m S v g ≤ score C N m S r f := by
  choose f hf using FreeSieve.maximum C N m S
  obtain ⟨r,_,hr⟩ := exists_max_image (insert 0 (range m))
    (fun r => score C N m S r (f r)) (insert_nonempty _ _)
  exact ⟨r,f r,fun v hv g => (hf v g).trans (hr v (mem_insert_of_mem hv))⟩

def uniform (C : ℝ) (N : ℕ) (S : Finset ℕ) (e : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ e m) ∧ (∑ m ∈ mods N, e m) ≤ 10*SliceTail.err N ∧
  ∀ m ∈ mods N, ∀ r ∈ range m, ∀ f : Rule,
    ((cell N m S r f).card:ℝ) ≤ charge C N m f + e m

theorem simultaneous {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∃ e, uniform C N S e := by
  filter_upwards [estimate hc] with N h
  intro D A hs ht S hS
  choose r f hf using maximum C N S
  let v (m : ℕ) := score C N m S (r m) (f m)
  let I := (mods N).filter fun m => 0 < v m
  refine ⟨fun m => max 0 (v m),fun _ => le_max_left _ _,?_,?_⟩
  · have hb := h D A hs ht S hS I (filter_subset _ _) r f
    refine le_trans ?_ hb
    unfold I
    rw [sum_filter]
    apply sum_le_sum
    intro m _
    change max 0 (v m) ≤ if 0 < v m then v m else 0
    split
    next hv => exact (max_eq_right hv.le).le
    next hv => exact (max_eq_left (not_lt.mp hv)).le
  · intro m _ s hs' g
    exact sub_le_iff_le_add'.mp ((hf m s hs' g).trans (le_max_right _ _))

end
end RowSieve
