import Tape68
/-! A new 17-state mod-six controller. The two choices of I0 are
equivalent on the input families proved here. States are numbered
A through Q, with A the blank start, I the entry, C the halt. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Wheel

def table (v : Bool) : Machine 17
  | 0 => (some (true,false,11),some (true,false,0))
  | 1 => (some (true,false,10),some (true,true,2))
  | 2 => (none,some (true,true,3))
  | 3 => (some (false,true,8),some (true,true,4))
  | 4 => (some (false,true,8),some (true,true,5))
  | 5 => (some (false,true,6),some (true,true,9))
  | 6 => (some (false,false,7),some (false,true,7))
  | 7 => (some (true,false,0),some (true,true,7))
  | 8 => (some (true,true,if v then 13 else 5),some (false,true,1))
  | 9 => (some (false,true,8),some (true,true,13))
  | 10 => (some (false,true,8),some (true,false,10))
  | 11 => (some (false,false,10),some (false,false,12))
  | 12 => (some (true,false,1),some (true,false,12))
  | 13 => (some (false,true,6),some (true,true,14))
  | 14 => (some (false,true,8),some (true,true,15))
  | 15 => (some (false,true,6),some (true,true,16))
  | _ => (some (false,true,6),some (true,true,5))

def passes (n : ℕ) := n=2 ∨ n=3 ∨ n%6=1 ∨ n%6=5
instance (n : ℕ) : Decidable (passes n) := by unfold passes;infer_instance

theorem primePass {n : ℕ} (h : n.Prime) : passes n := by
  have hn := h.two_le
  by_cases small : n≤3
  · unfold passes;omega
  have a := (Nat.prime_def_lt'.mp h).2 2 (by decide) (by omega)
  have b := (Nat.prime_def_lt'.mp h).2 3 (by decide) (by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at a b
  unfold passes
  omega

theorem window {n : ℕ} (lo : 2≤n) (hi : n≤24) : passes n ↔ n.Prime := by
  have check : ∀ d : Fin 25, 2≤d.val → (passes d.val ↔ d.val.Prime) := by decide +kernel
  exact check ⟨n,by omega⟩ lo

variable (v : Bool)

theorem boot : run (table v) (blank 0) 17=some (pair 8 2 2) := by
  have path : Go (table v) 17 (R 0 (zero 4 []) (zero 5 [])) (pairTape 8 2 2 [] []) := by
    cases v <;> rfl
  have init : view (R (0 : Fin 17) (zero 4 []) (zero 5 []))=blank 0 := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => exact allZero_zero 4 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 4 allZero_nil j
  have g := iterate_sound path
  rwa [init,view_pairTape allZero_nil allZero_nil] at g

theorem unit (q : ℕ) : run (table v) (pair 8 1 q) 2=some (output 2 (q+1)) :=
  two_step (m:=1) rfl rfl q

theorem halt (n : ℕ) : step (table v) (output 2 n)=none := output_halt rfl n

/-- After the special cases 2,3 the classifier cycles through F,J,N,O,P,Q. -/
def slot (i : ℕ) : Fin 17 :=
  match i%6 with
  | 0 => 5
  | 1 => 9
  | 2 => 13
  | 3 => 14
  | 4 => 15
  | _ => 16

def phase : ℕ → Fin 17
  | 0 => 3
  | 1 => 4
  | i+2 => slot i

def outlet (n : ℕ) : Fin 17 := if passes n then 8 else 6

lemma next (i : ℕ) : act (table v) (phase i) true=some (true,true,phase (i+1)) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    change act (table v) (slot j) true=some (true,true,slot (j+1))
    unfold slot
    have cases6 : j%6=0 ∨ j%6=1 ∨ j%6=2 ∨ j%6=3 ∨ j%6=4 ∨ j%6=5 := by omega
    rw [← Nat.mod_add_mod j 6 1]
    rcases cases6 with h|h|h|h|h|h <;> rw [h] <;> rfl

lemma leave (i : ℕ) : act (table v) (phase i) false=some (false,true,outlet (i+2)) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    change act (table v) (slot j) false=some (false,true,outlet (j+4))
    unfold slot outlet
    have cases6 : j%6=0 ∨ j%6=1 ∨ j%6=2 ∨ j%6=3 ∨ j%6=4 ∨ j%6=5 := by omega
    rcases cases6 with h|h|h|h|h|h <;> rw [h] <;>
      first | (rw [ite_eq_left (by unfold passes;omega)];rfl)
            | (rw [ite_eq_right (by unfold passes;omega)];rfl)

theorem rotate (n i : ℕ) (l r : Bits) :
    Go (table v) n (R (phase i) l (one n r)) (R (phase (i+n)) (one n l) r) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    have h := (Go.stepR (next v i) l (one n r)).plus (ih (i+1) (true::l))
    unfold one at h
    rw [rep_push,show i+1+n=i+(n+1) by omega] at h
    exact h.time (by omega)

theorem scan (p : ℕ) (hp : 2≤p) (l r : Bits) :
    Go (table v) (p+2) (R 8 l (one (p+1) (false::r)))
      (R (outlet p) (false::one p (false::l)) r) := by
  obtain ⟨n,rfl⟩ : ∃ n,p=n+2 := ⟨p-2,by omega⟩
  have start : Go (table v) 3 (R 8 l (one (n+2+1) (false::r)))
      (R (phase 0) (one 2 (false::l)) (one n (false::r))) := rfl
  have body := rotate v n 0 (one 2 (false::l)) (false::r)
  unfold one at body
  rw [Nat.zero_add,rep_add] at body
  exact ((start.plus body).plus (Go.stepR (leave v n) (one (n+2) (false::l)) r)).time (by omega)

end TM17.Wheel
#print axioms TM17.Wheel.primePass
#print axioms TM17.Wheel.window
#print axioms TM17.Wheel.boot
#print axioms TM17.Wheel.unit
#print axioms TM17.Wheel.halt
#print axioms TM17.Wheel.scan
