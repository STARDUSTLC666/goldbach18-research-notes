import RMask64
/-! A reusable extension of Extend62: only the 19 moves used by the
expanding orbit are assumed, and the initial odd block may have length
three. A finite entrance certificate may use any other moves. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Goldbach18.Grow64
open Cross49 Patch60 Masks61 Change62 RMask64

def core : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (none,some (true,true,6))
  | 2 => (some (false,false,15),some (true,false,2))
  | 3 => (none,some (false,true,16))
  | 4 => (some (true,false,7),none)
  | 6 => (none,some (false,true,7))
  | 7 => (some (false,false,10),some (true,true,8))
  | 8 => (some (false,false,9),some (true,true,7))
  | 9 => (some (true,false,15),some (true,false,9))
  | 10 => (some (true,true,15),none)
  | 14 => (some (false,true,3),some (true,true,0))
  | 15 => (some (false,true,14),some (true,false,2))
  | 16 => (some (true,false,4),none)
  | _ => (none,none)

def frame (n : ℕ) (r : Bits) :=
  R (14 : Fin 18) [false] (false::true::false::one (2*n+3) (false::r))
def margin : Bits := [false,true,true,true,false,true]

lemma outward (n : ℕ) (l r : Bits) :
    Go core (2*n+1) (R 7 l (one (2*n+1) r)) (R 8 (one (2*n+1) l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega]
    have x : Go core 2 (R 7 l (one (2*n+1+2) r))
        (R 7 (true::true::l) (one (2*n+1) r)) := rfl
    have g := x.plus (ih (true::true::l))
    unfold one at g
    rw [rep_push,rep_push] at g
    exact g.time (by omega)

theorem expand (n : ℕ) (r : Bits) :
    Go core (4*n+22) (frame n r) (frame (n+1) r) := by
  have a : Go core 11 (frame n r) (R 7 margin (one (2*n+1) (false::r))) := rfl
  have b := outward n margin (false::r)
  have c := Go.stepL (show act core 8 false=some (false,false,9) from rfl)
    (one (2*n+1) margin) r
  have d := Go.sweepL (show act core 9 true=some (true,false,9) from rfl)
    (2*n+1) margin (false::r)
  have e : Go core 8 (L 9 margin (one (2*n+1) (false::r))) (frame (n+1) r) := by
    unfold frame
    rw [show 2*(n+1)+3=2*n+1+4 by omega]
    rfl
  exact ((((a.plus b).plus c).plus d).plus e).time (by omega)

def Contains (A B : Machine 18) : Prop :=
  ∀ (s : Fin 18) (b : Bool), act A s b=none ∨ act B s b=act A s b
instance (A B : Machine 18) : Decidable (Contains A B) := by unfold Contains;infer_instance

variable {p q t i : ℕ} {r : Bits} {A B M : Machine 18} {z : Fin 18} {s : Start} {w : Word}

theorem transfer (h : Extends B M id) (a : Contains A B) : Extends A M id := by
  intro st b c d e f
  rcases a st b with g|g
  · rw [f] at g
    contradiction
  exact h st b c d e (g.trans f)

theorem orbit (h : Extends core M id)
    (a : run M (pair 14 p q) t=some (view (frame i r))) (m : ℕ) :
    run M (pair 14 p q) (t+2*m*m+(4*i+20)*m)=some (view (frame (i+m) r)) := by
  induction m with
  | zero => simpa using a
  | succ m ih =>
    rw [show t+2*(m+1)*(m+1)+(4*i+20)*(m+1)=t+2*m*m+(4*i+20)*m+(4*(i+m)+22) by ring,
      run_add,ih]
    exact h.run (iterate_sound (expand (i+m) r))

structure Proof where
  cube : Cube
  p : ℕ
  q : ℕ
  t : ℕ
  i : ℕ
  tail : Bits

local instance (p q : ℕ) : Decidable (Terminates p q) := by unfold Terminates;infer_instance

def verify (s : Start) (d : Proof) : Bool :=
  let A := machine (partialWord (fix s d.cube))
  decide (1≤d.p ∧ 2≤d.q ∧ Terminates d.p d.q ∧ Contains core A ∧
    snap A 14 d.p d.q d.t=some (canonical (frame d.i d.tail)))

theorem sound {d : Proof} (ok : verify s d=true) (h : w ∈ space (plan s true true))
    (hit : (mask d.cube (row w)).testBit (w 34).val=true) : ¬Valid (machine w) 14 z := by
  obtain ⟨hp,hq,odd,inc,a⟩ := of_decide_eq_true ok
  have e := covered (member h hit)
  have f := correct a
  rw [view_trim] at f
  have g : run (machine w) (pair 14 d.p d.q) d.t=some (view (frame d.i d.tail)) := e.run f
  intro v
  obtain ⟨n,l,_,halt⟩ := upper v hp hq odd
  obtain ⟨j,b,_⟩ := after (v.stops l) halt (orbit (transfer e inc) g (n+1))
  have : n+1 ≤ (4*d.i+20)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end Goldbach18.Grow64
#print axioms Goldbach18.Grow64.expand
#print axioms Goldbach18.Grow64.orbit
#print axioms Goldbach18.Grow64.sound
