import ThinReset
/-! Even rows. A whole block is exceptional if any candidate anywhere
in the block has a prime or small right operand. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM102.Thin
open Finset
open scoped Classical
noncomputable section

def bit (p : Prop) : ℕ := if p then 1 else 0

theorem orBound {p q : Prop} : bit (p ∨ q) ≤ bit p + bit q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit,hp,hq]

theorem union (F : ℕ → ℕ → Prop) (r : ℕ)
    (each : ∀ i, i < r → Sparse (fun j => bit (F i j))) :
    Sparse (fun j => bit (∃ i, i < r ∧ F i j)) := by
  induction r with
  | zero =>
    intro c
    exact ⟨0,by simp [tally,bit]⟩
  | succ r ih =>
    apply smaller _ (plus (ih (fun i hi => each i (by omega))) (each r (by omega)))
    intro j
    have eq : (∃ i, i < r+1 ∧ F i j) ↔ (∃ i, i<r ∧ F i j) ∨ F r j := by
      constructor
      · rintro ⟨i,h,u⟩
        by_cases e : i=r
        · exact Or.inr (e ▸ u)
        · exact Or.inl ⟨i,by omega,u⟩
      · rintro (⟨i,h,u⟩|u)
        · exact ⟨i,by omega,u⟩
        · exact ⟨r,by omega,u⟩
    rw [eq]
    exact orBound

theorem stride {g : ℕ → ℕ} (h : Sparse g) (z : ℕ) :
    Sparse (fun j => g (2*j+z)) := by
  intro c
  obtain ⟨A,H⟩ := h (2*c)
  refine ⟨A,fun x n => ?_⟩
  have bound : tally (fun j => g (2*j+z)) x n ≤ tally g (2*x+z) (2*n) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [last,Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,last,last]
      rw [show 2*(x+n)+z = 2*x+z+2*n by omega]
      omega
  have u := H (2*x+z) (2*n)
  rw [Nat.mul_assoc] at u
  have := Nat.mul_le_mul_left c bound
  omega

def eligible (b p : ℕ) : Prop := p ≤ b ∨ p.Prime

theorem exceptions (b : ℕ) : Sparse (fun j => bit (eligible b j)) := by
  apply smaller _ (plus (smallSparse b) primeSparse)
  intro j
  by_cases x : j ≤ b <;> by_cases y : j.Prime <;> simp [bit,eligible,small,prime,x,y]

def right (f : ℕ → ℕ → ℕ) (i k : ℕ) := 2*k+4-f (prev (2*k+2)) i

def opportunity (f : ℕ → ℕ → ℕ) (b r w k : ℕ) :=
  ∃ t, t<w ∧ ∃ i, i<r ∧ eligible b (right f i (k+t))

theorem rare (f : ℕ → ℕ → ℕ) (b r w : ℕ)
    (low : ∀ p i, i<r → f p i ≤ p) :
    Sparse (fun k => bit (opportunity f b r w k)) := by
  unfold opportunity
  apply union
  intro t _
  apply union
  intro i hi
  let a := fun p => p+2-f p i
  apply smaller _ (stride (sweepSparse a (exceptions b)) (2*t+2))
  intro j
  unfold right sweep
  have eq : 2*(j+t)+2=2*j+(2*t+2) := by omega
  rw [eq]
  let p := prev (2*j+(2*t+2))
  have le : p ≤ 2*j+(2*t+2) := prevLe _
  have u := low p i hi
  have sameArg : 2*(j+t)+4-f p i = a p + (2*j+(2*t+2)-p) := by unfold a;omega
  rw [sameArg]

/-- Upper Banach density zero, in integer form and uniform in the starting row.
Row k represents the even integer 2k+4. -/
theorem uniform (f : ℕ → ℕ → ℕ) (b r w : ℕ)
    (low : ∀ p i, i<r → f p i ≤ p) (C : ℕ) :
    ∃ L : ℕ, ∀ x n : ℕ, L ≤ n →
      C * tally (fun k => bit (opportunity f b r w k)) x n < n := by
  obtain ⟨A,h⟩ := rare f b r w low (2*C)
  refine ⟨A+1,fun x n hn => ?_⟩
  have u := h x n
  rw [Nat.mul_assoc] at u
  omega

end
end TM102.Thin
#print axioms TM102.Thin.uniform
