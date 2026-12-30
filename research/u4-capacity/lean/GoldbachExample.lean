import GoldbachCertificates

/-!
# Exact reallocation at N = 128

Each input has the wrong cardinality. Reallocation preserves the sum of every test.
All output character bounds use cancellation or a nonunit at each modulus.
-/
namespace MixExample
open Finset Real SwapAveraging SemiprimeReduction ResidueSwap CharacterTransfer PaddingWitness
noncomputable section

def d₁ : Finset ℕ := {19,31,61,103,107,113}
def a₁ : Finset ℕ := {9,15,21,25,33,35}
def d₂ : Finset ℕ := {67,83,89,97,101,109}
def a₂ : Finset ℕ := {4,27,39,45,51,63}

def X := original 128 ∪ (a₁ ∪ a₂)
def Y := original 128 \ (d₁ ∪ d₂)
def U := (original 128 \ d₁) ∪ a₁
def V := (original 128 \ d₂) ∪ a₂

theorem sizes : (original 128).card = 31 ∧ X.card = 43 ∧ Y.card = 19 ∧
    U.card = 31 ∧ V.card = 31 ∧ d₁.card = 6 ∧ d₂.card = 6 := by
  unfold X Y U V original a₁ a₂ d₁ d₂
  decide +kernel

theorem reallocate {G : Type} [AddCommMonoid G] (f : ℕ → G) :
    (∑ n ∈ X, f n) + (∑ n ∈ Y, f n) = (∑ n ∈ U, f n) + (∑ n ∈ V, f n) := by
  have he : X = U ∪ V ∧ Y = U ∩ V := by
    unfold X Y U V original a₁ a₂ d₁ d₂
    decide +kernel
  rw [he.1,he.2,sum_union_inter]

def saves (D A : Finset ℕ) :=
  ∀ q ∈ Icc 1 11, ∃ a ∈ A, ¬ a.Coprime q ∨ ∃ d ∈ D, a % q = d % q

theorem check {D A : Finset ℕ} (ha : A.card = 6) (hd : D.card = 6)
    (h : saves D A) : Tests 0 128 D A := by
  intro q _ χ hq
  have hq' : q ≤ 11 := by
    have hv : (q:ℝ) < 12 := hq.trans_lt (by
      rw [Real.sqrt_lt (by positivity) (by norm_num)]
      norm_num)
    exact Nat.le_of_lt_succ (by exact_mod_cast hv)
  obtain ⟨a,hm,hh⟩ := h q (mem_Icc.mpr ⟨NeZero.pos q,hq'⟩)
  have he {S : Finset ℕ} {n : ℕ} (hn : n ∈ S) :
      test χ S = χ (n : ZMod q) + test χ (S.erase n) := (add_sum_erase S _ hn).symm
  have hb : (11:ℝ) ≤ tolerance 0 128 := by
    rw [tolerance,Real.rpow_zero,mul_one]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  rw [he hm]
  apply le_trans _ hb
  rcases hh with hn|⟨d,hm',hc⟩
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime a q).mp hn),zero_add]
    refine (norm_sub_le_of_le (trivial_bound χ _) (trivial_bound χ _)).trans ?_
    norm_num [card_erase_of_mem hm,ha,hd]
  have hz : (a : ZMod q) = (d : ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hc
  rw [he hm',hz,add_sub_add_left_eq_sub]
  refine (norm_sub_le_of_le (trivial_bound χ _) (trivial_bound χ _)).trans ?_
  norm_num [card_erase_of_mem hm,card_erase_of_mem hm',ha,hd]

theorem both : Even 128 ∧ Shape 128 d₁ a₁ ∧ Tests 0 128 d₁ a₁ ∧
    Shape 128 d₂ a₂ ∧ Tests 0 128 d₂ a₂ := by
  refine ⟨by decide,?_,check (by decide) (by decide) ?_,?_,check (by decide) (by decide) ?_⟩
  · unfold Shape original d₁ a₁
    decide +kernel
  · unfold saves d₁ a₁
    decide +kernel
  · unfold Shape original d₂ a₂
    decide +kernel
  unfold saves d₂ a₂
  decide +kernel

end
end MixExample
