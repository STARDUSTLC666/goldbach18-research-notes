import Trial
import Modulo
import Control
import Mathlib.Tactic.Linarith

/-!
Exact times before a possible return to O. The marker O is suppressed only in
the measuring function mask. Erasure proves that these times apply to actual
steps, with no changes in the machine.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace New18

theorem ordinary_checked : Ordinary := control (block beginBlock beginTrial iteration endTrial)

theorem advanceMany (l r : Tape) (u s a b : ℕ) (le : u ≤ b) :
    Track (inner l r u s a b) (inner l r 0 (s+u) (a+u) (b-u))
      (u*(2*(s+b)+5)) := by
  induction u generalizing s a b with
  | zero =>
    rw [Nat.zero_mul,Nat.sub_zero]
    rfl
  | succ u ih =>
    cases b with
    | zero => omega
    | succ b =>
      have e := (advance l r u s a b).next (ih (s+1) (a+1) b (by omega))
      rw [show s+1+u=s+(u+1) by omega,show a+1+u=a+(u+1) by omega,
        show s+1+b=s+(b+1) by omega] at e
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_mul]
      convert e using 1
      omega

theorem earlyTrial (l r : Tape) (i d : ℕ) (lo : i+1 < d) :
    Track (trial l r i d) (trial l r (i+1) (d-1)) ((2*d+6)*(i+1)) := by
  obtain ⟨b,rfl⟩ : ∃ b, d=b+2 := ⟨d-2,by omega⟩
  have pre := (startTrace l r i (b+1)).next (advanceMany l r i 1 0 (b+1) (by omega))
  rw [Nat.add_comm 1 i,Nat.zero_add,show b+1-i=b-i+1 by omega] at pre
  have t := pre.next (failTrace l r i i (b-i))
  rw [show i+(b-i+1)=b+1 by omega,show 1+(b+1)=b+2 by omega] at t
  rw [show b+2-1=b+1 by omega,Nat.mul_succ,Nat.mul_comm _ i, Nat.mul_add i (2*(b+2)) 6]
  convert t using 1
  rw [Nat.mul_add i (2*(b+2)) 5]
  omega

theorem mandatory (l r : Tape) (n k : ℕ) (hb : 2*k+2 ≤ n) :
    ∃ t, Track (trial l r 0 (n-1)) (trial l r k (n-1-k)) t ∧
      3*t+k*(k+1)*(2*k+1) = (3*n+9)*k*(k+1) := by
  induction k with
  | zero => exact ⟨0,by rw [Nat.sub_zero]; rfl, by ring⟩
  | succ k ih =>
    obtain ⟨t,e,c⟩ := ih (by omega)
    have u := e.next (earlyTrial l r k (n-1-k) (by omega))
    rw [show n-1-k-1=n-1-(k+1) by omega] at u
    refine ⟨_,u,?_⟩
    have eq : 2*(n-1-k)+6+2*k=2*n+4 := by omega
    have eq' := congrArg (fun j => 3*j*(k+1)) eq
    linarith only [eq',c]

/-- A return to O after scanning a block of length n+1 costs at least
4 floor(n/2)^3 / 3 transitions. No primality assumption is needed. -/
theorem delay {n q t k : ℕ} (hk : 2*k ≤ n) (ht : 0<t)
    (endO : (run step (pair n q) t).s=.O) : 4*k^3 ≤ 3*t := by
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨u,h,c⟩ := mandatory [false] (Control.rtape q) n k (by omega)
    have v := (initTrace [false] (Control.rtape q) n (by omega)).next h
    rw [Control.at_pair] at v
    have past := (v.erase (by intro e; cases e)).2
    have large : n+u<t-1 := by
      by_contra no
      have a := past (t-1) (by omega)
      have e := run_add step (pair n q) 1 (t-1)
      rw [show 1+(t-1)=t by omega] at e
      exact a ((congrArg Conf.s e.symm).trans endO)
    have g := Nat.mul_le_mul_right (k*(k+1)) hk
    have x : 4*(k+1)^3 ≤ 3*(n+u+1) := by
      nlinarith only [c,g,hk, Nat.zero_le (k^2), Nat.zero_le k]
    omega

end New18
#print axioms New18.ordinary_checked
#print axioms New18.mandatory
#print axioms New18.delay
