import Grow64
/-! A pair of counters where the reset goes through F and R. 
The true branch is a counter with two permanent blanks per digit. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 13000
namespace Goldbach18.Triple66
open Cross49 Patch60 Masks61 Change62 RMask64

def core (d : Bool) : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (none,some (true,true,6))
  | 5 => (none,some (false,false,17))
  | 6 => (none,some (false,true,7))
  | 7 => (some (false,false,10),none)
  | 10 => (some (true,true,12),some (true,false,11))
  | 11 => (some (false,true,5),some (true,false,12))
  | 12 => (some (false,true,12),some (true,false,10))
  | 14 => (none,some (true,true,0))
  | 17 => (some (false,false,if d then 7 else 10),none)
  | _ => (none,none)

def dist (d : Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => dist d n + (if d then 3 else 2)

def digits (d : Bool) : Bits → Bits
  | [] => []
  | b::l => if d then false::false::b::digits d l else false::b::digits d l

def frame (d : Bool) (n : ℕ) (b : Bool) (l r : Bits) :=
  R (10 : Fin 18) (digits d l) (b :: rep false (dist d (n+1)) (true :: r))

def stack (d : Bool) (n : ℕ) (digitsLeft r : Bits) :=
  frame d n (digitsLeft.headD false) digitsLeft.tail r

def forward (d : Bool) := if d then 5 else 4
def rewind (d : Bool) (n : ℕ) := 1+dist d (n+1)+(if d then 8 else 7)
def cost (d : Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost d n + rewind d n + cost d n + forward d

lemma stretch (d : Bool) (n : ℕ) (l : Bits) :
    rep false (dist d n) (true::digits d l)=
      (rep false n (true::l)).headD false ::digits d (rep false n (true::l)).tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases d <;> cases n <;> simp only [dist,rep, Bool.false_eq_true,ite_false, ite_true] at ih ⊢
    all_goals first | rfl | rw [ih]; rfl

theorem carry (d : Bool) (n : ℕ) (l r : Bits) :
    Go (core d) (forward d)
      (frame d n true l r) (stack d (n+1) l r) := by
  cases d <;> cases l <;> rfl

theorem reset (d : Bool) (n : ℕ) (l r : Bits) :
    Go (core d) (rewind d n) (frame d n false l r)
      (stack d 0 (rep false n (true::l)) r) := by
  have a : Go (core d) 1 (frame d n false l r)
      (R 12 (true::digits d l) (rep false (dist d (n+1)) (true::r))) := rfl
  have f := Go.sweepR (show act (core d) 12 false=some (false,true,12) from rfl)
    (dist d (n+1)) (true::digits d l) (true::r)
  have t : Go (core d) (if d then 8 else 7)
      (R 12 (rep false (dist d (n+1)) (true::digits d l)) (true::r))
      (L 10 (rep false (dist d n) (true::digits d l)) (rep false (dist d 1) (true::r))) := by
    cases d <;> rfl
  rw [stretch d n l] at t
  exact (a.plus f).plus t

theorem overflow (d : Bool) (n : ℕ) (l r : Bits) :
    Go (core d) (cost d n) (stack d 0 (rep false n l) r) (stack d n l r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have a := ih (false::l)
    rw [rep_push] at a
    exact ((a.plus (reset d n l r)).plus (ih (true::l))).plus (carry d n l r)

def unit (d : Bool) := if d then 20 else 16

lemma duration (d : Bool) (n : ℕ) :
    cost d n + forward d + rewind d (n+1) = unit d * 2^n := by
  induction n with
  | zero => cases d <;> rfl
  | succ n ih =>
    rw [cost,pow_succ]
    simp only [rewind,dist] at ih ⊢
    cases d <;> simp only [unit,forward,Bool.false_eq_true, ite_false, ite_true] at ih ⊢ <;> omega

def mark (d : Bool) (n : ℕ) (r : Bits) :=
  stack d 0 (rep false n [true]) r

theorem double (d : Bool) (n : ℕ) (r : Bits) :
    Go (core d) (unit d * 2^n)
      (mark d n r) (mark d (n+1) r) := by
  exact (((overflow d n [true] r).plus (carry d n [] r)).plus
    (reset d (n+1) [] r)).time (duration d n)

def tail : Bits := [true,true,true,true,true,true,true]
def start (d : Bool) := if d then 36 else 33
def time (d : Bool) (n : ℕ) := unit d * 2^n + (if d then 16 else 17)

theorem entrance (d : Bool) : run (core d) (pair 14 3 2) (start d) =
    some (view (mark d 0 tail)) := by
  have t : snap (core d) 14 3 2 (start d) = some (canonical (mark d 0 tail)) := by
    cases d <;> decide +kernel
  rw [←view_trim]
  exact correct t

theorem powers (d : Bool) (n : ℕ) :
    run (core d) (pair 14 3 2) (time d n) = some (view (mark d n tail)) := by
  induction n with
  | zero => rw [show time d 0=start d by cases d <;> rfl];exact entrance d
  | succ n ih =>
    rw [show time d (n+1)=time d n + unit d * 2^n by unfold time;ring,run_add,ih]
    exact iterate_sound (double d n tail)

lemma beyond (d : Bool) (n : ℕ) : n<time d n := by
  have h := Nat.lt_two_pow_self (n:=n)
  cases d <;> simp only [time,unit,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem reject {k : ℕ} {d : Bool} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}
    (h : Extends (core d) M e) : ¬Valid M (e 14) z := by
  intro v
  obtain ⟨n,l,_,halt⟩ := upper v (p:=3) (q:=2) (by decide) (by decide) (.inr rfl)
  obtain ⟨j,t,_⟩ := after (v.stops l) halt (h.run (powers d n))
  have u := beyond d n
  omega

def pattern (d : Bool) : Cube := ⟨none,some 52,some 23,some 51,some (if d then 29 else 41)⟩

theorem exclude {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (t : w 20=52) (i : w 22=23) (j : w 24=51) (r : w 34=29 ∨ w 34=41) :
    ¬Valid (machine w) 14 z := by
  have u : ∃ d, (mask (pattern d) (row w)).testBit (w 34).val=true := by
    rcases r with e|e
    · refine ⟨true,?_⟩
      rw [row,t,i,j,e]
      exact RMask64.atColumn (some 29) 29
    refine ⟨false,?_⟩
    rw [row,t,i,j,e]
    exact RMask64.atColumn (some 41) 41
  obtain ⟨d,e⟩ := u
  have a : Grow64.Contains (core d) (machine (partialWord (fix .mid (pattern d)))) := by
    cases d <;> decide +kernel
  exact reject (z:=z) (e:=id) (Grow64.transfer (covered (member h e)) a)

end Goldbach18.Triple66
#print axioms Goldbach18.Triple66.stretch
#print axioms Goldbach18.Triple66.carry
#print axioms Goldbach18.Triple66.reset
#print axioms Goldbach18.Triple66.overflow
#print axioms Goldbach18.Triple66.duration
#print axioms Goldbach18.Triple66.double
#print axioms Goldbach18.Triple66.entrance
#print axioms Goldbach18.Triple66.powers
#print axioms Goldbach18.Triple66.beyond
#print axioms Goldbach18.Triple66.reject
#print axioms Goldbach18.Triple66.exclude
