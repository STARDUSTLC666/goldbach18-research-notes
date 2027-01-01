import ThinModulus
/-! Uniform sparsity of possible right operands, on every interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace TM102.Thin
open Finset

def tally (g : ℕ → ℕ) (x n : ℕ) := ∑ i ∈ range n, g (x+i)
def Sparse (g : ℕ → ℕ) := ∀ C : ℕ, ∃ A : ℕ, ∀ x n : ℕ, C*tally g x n ≤ n+A

theorem splitAt (g : ℕ → ℕ) (x n m : ℕ) :
    tally g x (n+m) = tally g x n + tally g (x+n) m := by
  simp [tally,sum_range_add,Nat.add_assoc]

theorem last (g : ℕ → ℕ) (x n : ℕ) :
    tally g x (n+1) = tally g x n + g (x+n) := by
  simp [tally,sum_range_succ]

theorem smaller {f g : ℕ → ℕ} (le : ∀ j, f j ≤ g j) (h : Sparse g) : Sparse f := by
  intro C
  obtain ⟨A,a⟩ := h C
  exact ⟨A,fun x n => le_trans
    (Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => le _)) (a x n)⟩

theorem plus {f g : ℕ → ℕ} (hf : Sparse f) (hg : Sparse g) :
    Sparse (fun j => f j + g j) := by
  intro c
  obtain ⟨a,A⟩ := hf (2*c)
  obtain ⟨b,B⟩ := hg (2*c)
  refine ⟨a+b,fun x n => ?_⟩
  have h := A x n
  have l := B x n
  rw [Nat.mul_assoc] at h l
  rw [tally,sum_add_distrib,Nat.mul_add]
  unfold tally at h l
  omega

def prime (j : ℕ) := if j.Prime then 1 else 0
def small (b j : ℕ) := if j ≤ b then 1 else 0

theorem sumPrime (x n : ℕ) : x.primeCounting' + tally prime x n = (x+n).primeCounting' := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [last,← Nat.add_assoc,ih,← Nat.add_assoc]
    exact (Nat.count_succ Nat.Prime _).symm

theorem unitBound (g : ℕ → ℕ) (h : ∀ i, g i ≤ 1) (x n : ℕ) : tally g x n ≤ n :=
  calc
    _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum (fun _ _ => h _)
    _ = _ := by simp

theorem primeSparse : Sparse prime := by
  intro c
  obtain ⟨m,mp,thin⟩ := modulus c
  let b := m+1
  have bound : ∀ x n, m < x → c*tally prime x n ≤ n+m := by
    intro x n ok
    have lim := Nat.primeCounting'_add_le mp.ne' ok n
    rw [← sumPrime] at lim
    have lim' := Nat.le_of_add_le_add_left lim
    apply (Nat.mul_le_mul_left c lim').trans
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_right _ thin).trans
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le n m) _
  refine ⟨c*b+m,fun x n => ?_⟩
  have h := unitBound prime (by intro i; unfold prime;split <;> omega)
  by_cases lo : b ≤ n
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [splitAt,Nat.mul_add]
    have h1 := Nat.mul_le_mul_left c (h x b)
    have h2 := bound (x+b) y (by unfold b;omega)
    omega
  · have := Nat.mul_le_mul_left c (le_trans (h x n) (le_of_not_ge lo))
    omega

theorem smallSparse (b : ℕ) : Sparse (small b) := by
  intro c
  refine ⟨c*(b+1),fun x n => ?_⟩
  have le : tally (small b) x n ≤ b+1 := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      by_cases hn : n ≤ b
      · exact (unitBound _ (by intro j;unfold small;split <;> omega) _ _).trans (by omega)
      · rw [last,small,ite_eq_right (by omega),Nat.add_zero]
        exact ih
  exact le_trans (Nat.mul_le_mul_left c le) (by omega)

end TM102.Thin
#print axioms TM102.Thin.primeSparse
