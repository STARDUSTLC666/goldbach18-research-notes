import GoldbachPackingEnergy

/-!
# Counting the overlaps between menus of disjoint options
-/

namespace PackingMenu
open Finset Real
open scoped Classical
noncomputable section

abbrev Edge := ℕ × ℕ

def pool (F : ℕ → ℕ → Finset Edge) (K : Finset ℕ) (q : ℕ) := K.biUnion (F q)

structure Menu where
  Q : Finset ℕ
  K : Finset ℕ
  F : ℕ → ℕ → Finset Edge
  B : ℝ
  T : ℝ
  hk : K.Nonempty
  hb : 0 ≤ B
  ht : 1 ≤ T
  size : ∀ q ∈ Q, ∀ i ∈ K, ((F q i).card:ℝ) ≤ B
  separate : ∀ q ∈ Q, ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (F q i) (F q j)
  degree : ∀ e : Edge, ((Q.filter fun q => e ∈ pool F K q).card:ℝ) ≤ T

namespace Menu
variable (M : Menu)

def load (Z : Finset Edge) (r : ℕ) : ℝ := (Z ∩ pool M.F M.K r).card
def bill (q r : ℕ) := ∑ i ∈ M.K, M.load (M.F q i) r
def total (J : Finset ℕ) (r : ℕ) := ∑ q ∈ J, M.bill q r

theorem nonneg (Z : Finset Edge) (r : ℕ) : 0 ≤ M.load Z r := Nat.cast_nonneg _
theorem bill_nonneg (q r : ℕ) : 0 ≤ M.bill q r := sum_nonneg fun _ _ => M.nonneg _ _
theorem total_nonneg (J : Finset ℕ) (r : ℕ) : 0 ≤ M.total J r :=
  sum_nonneg fun _ _ => M.bill_nonneg _ _

theorem overlap (Z : Finset Edge) {q : ℕ} (hq : q ∈ M.Q) :
    ∑ i ∈ M.K, (((M.F q i ∩ Z).card):ℝ) = M.load Z q := by
  have hd : (M.K : Set ℕ).PairwiseDisjoint (fun i => M.F q i ∩ Z) :=
    fun i hi j hj h => (M.separate q hq i hi j hj h).mono inter_subset_left inter_subset_left
  have he : M.K.biUnion (fun i => M.F q i ∩ Z) = Z ∩ pool M.F M.K q := by
    ext e
    simp only [pool,mem_biUnion,mem_inter]
    grind
  rw [← Nat.cast_sum,← card_biUnion hd,he,load]

theorem sum_load (Z : Finset Edge) :
    ∑ r ∈ M.Q, M.load Z r ≤ Z.card * M.T := by
  have h (r : ℕ) : M.load Z r =
      ∑ e ∈ Z, (if e ∈ pool M.F M.K r then (1:ℝ) else 0) := by
    rw [sum_boole,filter_mem_eq_inter,load]
  simp_rw [h]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e _ => ?_
  rw [sum_boole]
  exact M.degree e

theorem total_bound {J : Finset ℕ} (hJ : J ⊆ M.Q) {r : ℕ} (hr : r ∈ M.Q) :
    M.total J r ≤ M.K.card * (M.B * M.T) := by
  have hq (q : ℕ) (hq : q ∈ J) :
      M.bill q r = M.load (pool M.F M.K r) q :=
    M.overlap _ (hJ hq)
  have hs : ((pool M.F M.K r).card:ℝ) ≤ M.K.card * M.B := by
    have hh := (Nat.cast_le (α:=ℝ) |>.mpr
      (card_biUnion_le (s:=M.K) (t:=M.F r)))
    rw [Nat.cast_sum] at hh
    simpa only [pool,sum_const,nsmul_eq_mul] using hh.trans (sum_le_sum (M.size r hr))
  unfold total
  rw [sum_congr rfl hq]
  refine (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => M.nonneg _ _)).trans ?_
  rw [← mul_assoc]
  exact (M.sum_load _).trans (mul_le_mul_of_nonneg_right hs (zero_le_one.trans M.ht))

theorem mono {U V : Finset Edge} (h : U ⊆ V) (r : ℕ) : M.load U r ≤ M.load V r :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter h (Subset.refl _)))

theorem energy_le {Z : Finset Edge} (hz : (Z.card:ℝ) ≤ M.B) :
    PackingEnergy.energy M.Q (M.load Z) ≤ M.B * (M.B*M.T) := by
  have h (r : ℕ) (_ : r ∈ M.Q) : M.load Z r ^ 2 ≤ M.B * M.load Z r := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
      (card_le_card inter_subset_left)).trans hz) (M.nonneg _ _)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((M.sum_load _).trans (mul_le_mul_of_nonneg_right hz
    (zero_le_one.trans M.ht))) M.hb

end Menu
end
end PackingMenu
