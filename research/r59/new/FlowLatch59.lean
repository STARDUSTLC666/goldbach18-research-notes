import FlowRecover59
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow59
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}



abbrev Window := Bool × Bool × Bool × Bool × Bool
def past (f : ℕ → Bool) (n i : ℕ) := if i≤n then f (n-i) else false
def window (f : ℕ → Bool) (n : ℕ) : Window :=
  (f n,past f n 1,past f n 2,past f n 3,past f n 4)
def shiftIn (w : Window) (z : Bool) : Window :=
  (z,w.1,w.2.1,w.2.2.1,w.2.2.2.1)
def reset (w : Window) (z : Bool) :=
  !z && w.1 && w.2.1 && w.2.2.1 && w.2.2.2.1 && w.2.2.2.2

lemma shifting (f : ℕ → Bool) (n : ℕ) :
    shiftIn (window f n) (f (n+1)) = window f (n+1) := by
  simp [shiftIn,window,past]

lemma resetting (f : ℕ → Bool) (n : ℕ) :
    reset (window f n) (f (n+1)) = stamp f (n+1) := by
  by_cases v : 4≤n
  · simp [reset,window,past,stamp,v,show 3≤n by omega,show 2≤n by omega,show 1≤n by omega]
  simp [reset,window,past,stamp,v]

def feed (x : ℕ) (w : Window × ℕ) (z : Bool) : Window × ℕ :=
  (shiftIn w.1 z, if reset w.1 z then 0 else
    min (x+2) (w.2 + if w.1.1=false ∧ z=true then 1 else 0))

def latch (x : ℕ) (f : ℕ → Bool) : ℕ → Window × ℕ
  | 0 => ((f 0,false,false,false,false),0)
  | n+1 => feed x (latch x f n) (f (n+1))

theorem finite_state (x : ℕ) (f : ℕ → Bool) (n : ℕ) :
    latch x f n = (window f n,min (x+2) (scan f n).2) := by
  induction n with
  | zero => simp [window,past,latch,scan]
  | succ n ih =>
    rw [latch,ih,feed,scan]
    simp only [shifting,resetting]
    split <;> simp only [window] <;> congr 1
    by_cases a : f n=false ∧ f (n+1)=true <;> simp [a]; omega

theorem bounded (x : ℕ) (f : ℕ → Bool) (n : ℕ) :
    (latch x f n).2 ≤ x+2 := by
  rw [finite_state]
  exact min_le_left _ _

theorem lamp (x n : ℕ) :
    (meter x n).2 ≤ x+1 ↔ (latch x (stream x) n).2 ≠ x+2 := by
  rw [finite_state]
  unfold meter
  dsimp
  omega

theorem bounded_monitor : FullNoRepeat ↔
    ∀ x : ℕ, ∃ T, ∀ n ≥ T, (latch x (stream x) n).2 ≠ x+2 := by
  simp only [no_clock,lamp]

theorem bounded_sample : FullNoRepeat ↔
    ∀ x : ℕ, (latch x (stream x) (deadline x)).2 ≠ x+2 := by
  simp only [finite_sample,sample,lamp]
end New18.Room.Flow59

#print axioms New18.Room.Flow59.finite_state
#print axioms New18.Room.Flow59.bounded_monitor
#print axioms New18.Room.Flow59.bounded_sample
