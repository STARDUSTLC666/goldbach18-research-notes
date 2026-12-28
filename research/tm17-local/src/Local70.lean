import Wheel68
/-! # A 17-state mod-six table with local left rejection

In the construction names D starts on the blank tape and A handles
pairs. Here A and D are exchanged throughout so that the initial state
is 0. A successful scan writes one over its trailing zero. A failed scan
retains that zero and starts the return from the very next cell.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace TM17.Local
open Wheel (passes primePass window slot)

def table : Machine 17
  | 0 => (some (true,true,3),some (true,true,4))
  | 1 => (some (true,false,8),some (true,true,2))
  | 2 => (none,some (true,true,0))
  | 3 => (some (false,true,1),some (false,true,1))
  | 4 => (some (true,true,3),some (true,true,5))
  | 5 => (some (false,true,6),some (true,true,9))
  | 6 => (some (false,false,11),some (true,false,7))
  | 7 => (some (true,false,11),some (false,false,4))
  | 8 => (some (true,false,7),some (true,false,8))
  | 9 => (some (true,true,3),some (true,true,13))
  | 10 => (some (false,true,3),some (true,false,10))
  | 11 => (some (false,false,8),some (false,false,12))
  | 12 => (some (true,false,10),some (true,false,12))
  | 13 => (some (false,true,6),some (true,true,14))
  | 14 => (some (true,true,3),some (true,true,15))
  | 15 => (some (false,true,6),some (true,true,16))
  | _ => (some (false,true,6),some (true,true,5))

abbrev C (p q : ℕ) := pair (3 : Fin 17) p q
abbrev H (s : ℕ) := output (2 : Fin 17) s

theorem boot : run table (blank 0) 23=some (C 2 2) := by
  have path : Go table 23 (R 0 (zero 2 []) (zero 7 [])) (pairTape 3 2 2 [] []) := rfl
  have init : view (R (0 : Fin 17) (zero 2 []) (zero 7 []))=blank 0 := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => exact allZero_zero 2 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 6 allZero_nil j
  have g := iterate_sound path
  rwa [init,view_pairTape allZero_nil allZero_nil] at g

theorem unit (q : ℕ) : run table (C 1 q) 2=some (H (q+1)) :=
  two_step (m:=1) rfl rfl q

theorem halt (n : ℕ) : step table (H n)=none := output_halt rfl n

def phase : ℕ → Fin 17
  | 0 => 0
  | 1 => 4
  | i+2 => slot i

def outlet (n : ℕ) : Fin 17 := if passes n then 3 else 6

lemma next (i : ℕ) : act table (phase i) true=some (true,true,phase (i+1)) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    change act table (slot j) true=some (true,true,slot (j+1))
    unfold slot
    have cases6 : j%6=0 ∨ j%6=1 ∨ j%6=2 ∨ j%6=3 ∨ j%6=4 ∨ j%6=5 := by omega
    rw [← Nat.mod_add_mod j 6 1]
    rcases cases6 with h|h|h|h|h|h <;> rw [h] <;> rfl

lemma leave (i : ℕ) : act table (phase i) false=some (decide (passes (i+2)),true,outlet (i+2)) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    change act table (slot j) false=some (decide (passes (j+4)),true,outlet (j+4))
    unfold slot outlet
    have cases6 : j%6=0 ∨ j%6=1 ∨ j%6=2 ∨ j%6=3 ∨ j%6=4 ∨ j%6=5 := by omega
    rcases cases6 with h|h|h|h|h|h <;> rw [h] <;>
      first | (have good : passes (j+4) := by unfold passes; omega
               rw [ite_eq_left good,decide_eq_true good];rfl)
            | (have bad : ¬passes (j+4) := by unfold passes; omega
               rw [ite_eq_right bad,decide_eq_false bad];rfl)

theorem rotate (n i : ℕ) (l r : Bits) :
    Go table n (R (phase i) l (one n r)) (R (phase (i+n)) (one n l) r) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    have h := (Go.stepR (next i) l (one n r)).plus (ih (i+1) (true::l))
    unfold one at h
    rw [rep_push,show i+1+n=i+(n+1) by omega] at h
    exact h.time (by omega)

theorem scan (p : ℕ) (hp : 2≤p) (l r : Bits) :
    Go table (p+2) (R 3 l (one (p+1) (false::r)))
      (R (outlet p) (decide (passes p)::one p (false::l)) r) := by
  obtain ⟨n,rfl⟩ : ∃ n,p=n+2 := ⟨p-2,by omega⟩
  have start : Go table 3 (R 3 l (one (n+2+1) (false::r)))
      (R (phase 0) (one 2 (false::l)) (one n (false::r))) := rfl
  have body := rotate n 0 (one 2 (false::l)) (false::r)
  unfold one at body
  rw [Nat.zero_add,rep_add] at body
  exact ((start.plus body).plus (Go.stepR (leave n) (one (n+2) (false::l)) r)).time (by omega)

end TM17.Local
#print axioms TM17.Local.boot
#print axioms TM17.Local.unit
#print axioms TM17.Local.halt
#print axioms TM17.Local.scan
