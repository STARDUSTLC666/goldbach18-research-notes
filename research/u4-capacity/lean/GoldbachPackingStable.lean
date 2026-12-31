import GoldbachPackingMenu

/-!
# Greedy extension with a uniform bound on collisions in every round
-/

namespace PackingMenu
open Finset Real
open scoped Classical
noncomputable section

open PackingEnergy

namespace Menu
variable (M : Menu)

def stable (J : Finset ℕ) (Z : Finset Edge) : Prop :=
  (Z.card:ℝ) ≤ J.card * M.B ∧
  M.K.card * energy M.Q (M.load Z) ≤
    4 * pair M.Q (M.load Z) (M.total J) + M.K.card * (J.card * (M.B * (M.B*M.T)))

def margin (E : ℝ) := 0 ≤ E ∧ 20 * M.Q.card * (M.B*M.T)^2 ≤ (M.K.card*E)^2

theorem limit {J : Finset ℕ} {Z : Finset Edge} {E : ℝ} (hJ : J ⊆ M.Q)
    (hz : M.stable J Z) (he : M.margin E) {q : ℕ} (hq : q ∈ M.Q) :
    2 * M.load Z q ≤ M.K.card*E := by
  have hb := M.hb
  have ht := M.ht
  have hk : (0:ℝ) < M.K.card := Nat.cast_pos.mpr (card_pos.mpr M.hk)
  have hj : (J.card:ℝ) ≤ M.Q.card := Nat.cast_le.mpr (card_le_card hJ)
  have hs := (M.sum_load Z).trans (mul_le_mul_of_nonneg_right hz.1 (zero_le_one.trans ht))
  have h := individual hk (mul_nonneg hb (zero_le_one.trans ht)) (fun _ _ => M.nonneg Z _)
    (fun _ hr => M.total_bound hJ hr) hs hz.2 hq
  have h₁ : M.B*(M.B*M.T) ≤ (M.B*M.T)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb ht) (by positivity)
  refine le_of_sq_le_sq (le_trans ?_ he.2) (mul_nonneg (by positivity) he.1)
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) J.card),
    mul_le_mul_of_nonneg_right hj (sq_nonneg (M.B*M.T))]

theorem pick {q : ℕ} (hq : q ∈ M.Q) (Z : Finset Edge) :
    ∃ i ∈ M.K, M.K.card * ((M.F q i ∩ Z).card:ℝ) ≤ 2 * M.load Z q ∧
      M.K.card * pair M.Q (M.load Z) (M.load (M.F q i)) ≤ 2 * pair M.Q (M.load Z) (M.bill q) := by
  refine choose_two M.K M.hk (fun i => ((M.F q i ∩ Z).card:ℝ))
    (fun i => pair M.Q (M.load Z) (M.load (M.F q i))) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (M.nonneg _ _) (M.nonneg _ _))
    (M.overlap Z hq).le ?_
  unfold pair bill
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl (fun r _ => (mul_sum _ _ _).symm))

theorem extend {J : Finset ℕ} {Z : Finset Edge} {E : ℝ} (hJ : J ⊆ M.Q)
    (hz : M.stable J Z) (he : M.margin E) {q : ℕ} (hq : q ∈ M.Q) (hnew : q ∉ J) :
    ∃ i ∈ M.K, ∃ Y ⊆ M.F q i, Disjoint Y Z ∧
      (((M.F q i) \ Y).card:ℝ) ≤ E ∧ M.stable (insert q J) (Y ∪ Z) := by
  obtain ⟨i,hi,h₁,h₂⟩ := M.pick hq Z
  let Y := (M.F q i) \ Z
  have hy : Y ⊆ M.F q i := sdiff_subset
  have hd : Disjoint Y Z := disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have hk : (0:ℝ) < M.K.card := Nat.cast_pos.mpr (card_pos.mpr M.hk)
  have hsize : (Y.card:ℝ) ≤ M.B := (Nat.cast_le.mpr (card_le_card hy)).trans (M.size q hq i hi)
  refine ⟨i,hi,Y,hy,hd,?_,?_,?_⟩
  · have hu : M.F q i \ Y = M.F q i ∩ Z := by ext; simp [Y]
    rw [hu]
    exact le_of_mul_le_mul_left (h₁.trans (M.limit hJ hz he hq)) hk
  · rw [card_union_of_disjoint hd,card_insert_of_notMem hnew]
    push_cast
    linarith only [hz.1,hsize]
  · have h₃ : pair M.Q (M.load Z) (M.load Y) ≤ pair M.Q (M.load Z) (M.load (M.F q i)) :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (M.mono hy r) (M.nonneg Z r)
    have h₄ := step hk (fun r _ => M.nonneg Y r) (fun r _ => M.total_nonneg J r)
      (fun r _ => M.bill_nonneg q r) hz.2
      ((mul_le_mul_of_nonneg_left h₃ hk.le).trans h₂) (M.energy_le hsize)
    have ha : M.load (Y ∪ Z) = fun r => M.load Y r + M.load Z r := by
      funext r
      rw [load,union_inter_distrib_right,card_union_of_disjoint
        (hd.mono inter_subset_left inter_subset_left),Nat.cast_add]
      rfl
    have hw : M.total (insert q J) = fun r => M.bill q r + M.total J r := by
      funext r
      exact sum_insert hnew
    rw [ha,hw,card_insert_of_notMem hnew,Nat.cast_add,
      Nat.cast_one,add_comm (J.card:ℝ),add_mul,one_mul]
    exact h₄

end Menu
end
end PackingMenu
