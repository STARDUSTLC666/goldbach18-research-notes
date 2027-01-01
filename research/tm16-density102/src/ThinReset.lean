import ThinWindow
/-! A moving right operand advances one position per row between prime resets.
Sparsity is uniform in the length and the position of the window. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM102.Thin
open Finset

def prev (j : ℕ) := Nat.findGreatest Nat.Prime j
def sweep (g a : ℕ → ℕ) (j : ℕ) := g (a (prev j) + (j-prev j))

theorem prevLe (j : ℕ) : prev j ≤ j := Nat.findGreatest_le _
theorem prevPrime {j : ℕ} (h : 0 < prev j) : Nat.Prime (prev j) := by
  by_cases two : 2 ≤ j
  · exact Nat.findGreatest_spec two (by decide : Nat.Prime 2)
  · have e : j=0 ∨ j=1 := by omega
    rcases e with rfl|rfl <;> contradiction

theorem same {u v : ℕ} (lo : prev v ≤ u) (hi : u ≤ v) : prev u = prev v := by
  refine le_antisymm (Nat.findGreatest_mono (fun _ h => h) hi) ?_
  by_cases h : 0 < prev v
  · exact Nat.le_findGreatest lo (prevPrime h)
  · omega

theorem flat (g a : ℕ → ℕ) (x n : ℕ) (ok : prev (x+n) ≤ x) :
    tally (sweep g a) x (n+1) =
      tally g (a (prev (x+n)) + (x-prev (x+n))) (n+1) := by
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  unfold sweep
  rw [same (u:=x+i) (v:=x+n) (by omega) (by omega)]
  congr 1
  omega

theorem firstPrime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    1 ≤ tally prime p (k+1) := by
  rw [Nat.add_comm,splitAt]
  have start : tally prime p 1 = 1 := by rw [tally,sum_range_one];simp [prime,hp]
  rw [start];omega

theorem resetBound (g a : ℕ → ℕ) (c A : ℕ)
    (bound : ∀ x n, c*tally g x n ≤ n+A) (x n : ℕ) :
    c*tally (sweep g a) x n ≤ n + A*(tally prime x n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [tally]
    | succ n =>
      by_cases lo : prev (x+n) ≤ x
      · rw [flat g a _ _ lo,Nat.mul_add,Nat.mul_one]
        exact (bound _ _).trans (by omega)
      · let s := prev (x+n)-x
        have up := prevLe (x+n)
        have eq : prev (x+n)=x+s := by unfold s;omega
        have hp : (x+s).Prime := by rw [← eq];exact prevPrime (by omega)
        obtain ⟨k,rfl'⟩ : ∃ k, n=s+k := ⟨n-s,by omega⟩
        have h := ih s (by omega)
        have h' : prev (x+s+k) ≤ x+s := by rw [Nat.add_assoc,← rfl',eq]
        have l := firstPrime hp k
        rw [rfl',Nat.add_assoc,splitAt,splitAt prime,Nat.mul_add,flat g a _ _ h']
        have step := Nat.add_le_add h (bound (a (prev (x+s+k))+(x+s-prev (x+s+k))) (k+1))
        apply step.trans
        have mul := Nat.mul_le_mul_left A l
        rw [Nat.mul_one] at mul
        simp only [Nat.mul_add,Nat.mul_one]
        omega

theorem sweepSparse {g : ℕ → ℕ} (a : ℕ → ℕ) (h : Sparse g) : Sparse (sweep g a) := by
  intro c
  obtain ⟨A,lim⟩ := h (2*c)
  obtain ⟨B,rate⟩ := primeSparse A
  refine ⟨A+B,fun x n => ?_⟩
  have hi := resetBound g a _ _ lim x n
  rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at hi
  have := rate x n
  omega

end TM102.Thin
#print axioms TM102.Thin.sweepSparse
