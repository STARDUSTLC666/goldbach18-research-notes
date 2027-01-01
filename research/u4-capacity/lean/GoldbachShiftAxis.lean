import GoldbachShiftIndependent

/-!
# Count exceptional cells by their smaller and larger prime factors
-/

namespace ShiftAxis
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent FanBudget FanPool FanScale

def line (f g : ℕ → ℕ) (U : Finset ℕ) (i : ℕ) := (U.filter fun a => f a = i).image g
def poor (f g : ℕ → ℕ) (U : Finset ℕ) (k : ℕ) (x : ℕ) :=
  (later (line f g U (f x)) (g x)).card < k
def inner (U : Finset ℕ) (k : ℕ) :=
  U.filter fun x => ¬poor Nat.minFac other U k x ∧ ¬poor other Nat.minFac U k x

def coords (f g : ℕ → ℕ) (U : Finset ℕ) (n : ℕ) :=
  ∀ x ∈ U, f x * g x = x ∧ f x ∈ range n ∧ g x ∈ range n

def bound (C : ℝ) (N : ℕ) := ⌊high (C+2) N⌋₊ + 1

variable {n k N : ℕ} {C B c : ℝ} {U : Finset ℕ} {f g : ℕ → ℕ}

theorem axes (hu : U ⊆ catalog C N) :
    coords Nat.minFac other U (bound C N) := by
  intro x hx
  obtain ⟨_,_,_,p,q,hp,hq,hl,he,_,hh⟩ := props (hu hx)
  have hv := Nat.le_floor hh.le
  rw [← he,FanIncidence.column hp hq hl,FanLoad.least hp hq hl]
  exact ⟨rfl,mem_range.mpr (Nat.lt_succ_of_le (hl.trans hv)),
    mem_range.mpr (Nat.lt_succ_of_le hv)⟩

theorem transpose (h : coords f g U n) : coords g f U n :=
  fun x hx => ⟨(mul_comm _ _).trans (h x hx).1,(h x hx).2.2,(h x hx).2.1⟩

theorem narrow (h : coords f g U n)
    (hp : ∀ S : Finset ℕ, S ⊆ range n → free S → (S.card:ℝ) ≤ B*(n:ℝ)^(1-c)) :
    ((U.filter (poor f g U k)).card:ℝ) ≤ n * (k * (B*(n:ℝ)^(1-c))) := by
  let V := U.filter (poor f g U k)
  have hl (i : ℕ) : line f g U i ⊆ range n := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact (h x (mem_filter.mp hx).1).2.2
  have hs (i : ℕ) (_ : i ∈ range n) :
      ((V.filter fun x => f x = i).card:ℝ) ≤ k * (B*(n:ℝ)^(1-c)) := by
    apply le_trans _ (few hp (hl i) k)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn g
    · intro x hx
      obtain ⟨hxv,hi⟩ := mem_filter.mp hx
      obtain ⟨hh,hp'⟩ := mem_filter.mp hxv
      subst i
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨hh,rfl⟩,rfl⟩,hp'⟩
    intro x hx y hy he
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    obtain ⟨hy,hj⟩ := mem_filter.mp hy
    exact (h x (mem_filter.mp hx).1).1.symm.trans
      ((congrArg₂ (· * ·) (hi.trans hj.symm) he).trans (h y (mem_filter.mp hy).1).1)
  have hm := sum_le_sum hs
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun x hx => (h x (mem_filter.mp hx).1).2.1),sum_const,card_range,
    nsmul_eq_mul] at hm
  exact hm

theorem loss (hu : U ⊆ catalog C N) (hn : n = bound C N)
    (hp : ∀ S : Finset ℕ, S ⊆ range n → free S → (S.card:ℝ) ≤ B*(n:ℝ)^(1-c)) (k : ℕ) :
    ((U \ inner U k).card:ℝ) ≤ 2 * n * (k * (B*(n:ℝ)^(1-c))) := by
  subst n
  have hh : U \ inner U k ⊆ (U.filter (poor Nat.minFac other U k)) ∪
      U.filter (poor other Nat.minFac U k) := by
    intro x hx
    simp only [inner,Finset.mem_sdiff,mem_filter,mem_union] at hx ⊢
    tauto
  have hw := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hw
  linarith only [hw,narrow (k:=k) (axes hu) hp,narrow (k:=k) (transpose (axes hu)) hp]

end
end ShiftAxis
