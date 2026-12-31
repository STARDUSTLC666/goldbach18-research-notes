import GoldbachRareCut

/-!
# A single sparse set for all fixed character bounds
-/

namespace RareMean
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RarePowers RareCut

def targets (X : ℕ) := (Ioc 0 X).filter weak
def major (S : ℕ → ℝ) (n : ℕ) := S n * ((n-1:ℕ):ℝ)
def deviation (S : ℕ → ℝ) (X : ℕ) :=
  ∑ n ∈ Ioc 0 X, |weighted n - major S n|

def Controlled (S : ℕ → ℝ) : Prop :=
  (∀ n, Even n → 2 ≤ n → 1 ≤ S n) ∧
  ∀ k : ℕ, deviation S =O[atTop] (fun X : ℕ => (X:ℝ)^2 / (log X)^k)

theorem threshold {X : ℕ} {Y : ℝ} (hY : 0 < Y) (S : ℕ → ℝ)
    (h : ∀ n ∈ targets X, Y < n → (n:ℝ) / 4 ≤ |weighted n - major S n|) :
    ((targets X).card:ℝ) ≤ Y + 4 * deviation S X / Y := by
  let T := targets X
  let F := T.filter fun n : ℕ => (n:ℝ) ≤ Y
  let G := T.filter fun n : ℕ => ¬ (n:ℝ) ≤ Y
  have hi : F ⊆ Ioc 0 ⌊Y⌋₊ := by
    intro n hn
    obtain ⟨he,hf⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp he).1).1, Nat.le_floor hf⟩
  have hf : (F.card:ℝ) ≤ Y := by
    refine le_trans ?_ (Nat.floor_le hY.le)
    exact Nat.cast_le.mpr ((card_le_card hi).trans_eq (by simp))
  have hg : G ⊆ Ioc 0 X := (filter_subset _ _).trans (filter_subset _ _)
  have hm (n : ℕ) (hn : n ∈ G) : Y / 4 ≤ |weighted n - major S n| := by
    obtain ⟨ht,hn⟩ := mem_filter.mp hn
    have hv := lt_of_not_ge hn
    exact (div_le_div_of_nonneg_right hv.le (by norm_num : (0:ℝ) ≤ 4)).trans (h n ht hv)
  have he : ∑ _ ∈ G, Y / 4 ≤ deviation S X := (sum_le_sum hm).trans
    (sum_le_sum_of_subset_of_nonneg hg fun _ _ _ => abs_nonneg _)
  rw [sum_const,nsmul_eq_mul] at he
  have hc : F.card + G.card = (targets X).card := card_filter_add_card_filter_not _
  rw [← hc,Nat.cast_add]
  exact add_le_add hf ((le_div_iff₀ hY).mpr (by linarith only [he]))

theorem savings {S : ℕ → ℝ} (hs : Controlled S) (k : ℕ) :
    (fun X : ℕ => ((targets X).card:ℝ)) =O[atTop]
      (fun X : ℕ => (X:ℝ)/(log X)^k) := by
  obtain ⟨D,hD,hmean⟩ := (hs.2 (2*k)).exists_pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (RareCut.gap hs.1)
  apply Asymptotics.IsBigO.of_bound (1+4*D)
  filter_upwards [hmean,slow k K, eventually_gt_atTop 1] with X h hs' hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  have hk : (K:ℝ) ≤ X / (log X)^k := (le_div_iff₀ (by positivity)).mpr
    (hs'.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx'.le)))
  have h₀ := threshold (X:=X) (Y:=X/(log X)^k) (by positivity) S
    (fun n hn hv => hK n (Nat.cast_le (α:=ℝ) |>.mp (hk.trans hv.le)) (mem_filter.mp hn).2)
  have hd : 0 ≤ deviation S X := sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.norm_of_nonneg hd,Real.norm_of_nonneg (by positivity)] at h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  refine h₀.trans ?_
  calc
    _ ≤ X/(log X)^k + 4 * (D * ((X:ℝ)^2 / (log X)^(2*k))) / (X/(log X)^k) := by gcongr
    _ = _ := by rw [mul_comm 2 k,pow_mul]; field_simp

end
end RareMean
