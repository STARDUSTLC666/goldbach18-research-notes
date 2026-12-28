import Zig64
/-! The head reverses at the opposite endpoint from Zig64. Its K state
erases and restores a single bit at each encounter of a fresh 01 tile. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
namespace Goldbach18.Zig66
open Cross49 Patch60 Masks61 Change62 RMask64
open Zig64 (tiles push)

def core : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (none,some (true,true,6))
  | 5 => (none,some (false,false,17))
  | 6 => (none,some (false,true,7))
  | 7 => (some (false,false,10),none)
  | 10 => (some (true,true,12),some (true,false,11))
  | 11 => (some (false,false,10),some (true,false,12))
  | 12 => (some (false,true,5),some (true,false,10))
  | 14 => (none,some (true,true,0))
  | 17 => (some (false,true,10),none)
  | _ => (none,none)

lemma outward (n : ℕ) (l r : Bits) :
    Go core (4*n) (R 10 l (false::tiles false n r))
      (R 10 (tiles false n l) (false::r)) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have a : Go core 4 (R 10 l (false::tiles false (n+1) r))
        (R 10 (false::(!false)::l) (false::tiles false n r)) := rfl
    have g := a.plus (ih (false::(!false)::l))
    rw [push] at g
    exact g.time (by omega)

lemma inward (n : ℕ) (l r : Bits) :
    Go core (2*n) (R 10 (tiles false n l) (true::r))
      (R 10 l (true::tiles false n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have a : Go core 2 (R 10 (tiles false (n+1) l) (true::r))
        (R 10 (tiles false n l) (true::false::(!false)::r)) := rfl
    have g := a.plus (ih (false::(!false)::r))
    rw [push] at g
    exact g.time (by omega)

def frame (n : ℕ) (r : Bits) := R (10 : Fin 18) [] (false::tiles false (n+1) (true::r))

theorem expand (n : ℕ) (r : Bits) :
    Go core (6*n+10) (frame n r) (frame (n+1) r) := by
  have a := outward (n+1) [] (true::r)
  have b : Go core 2 (R 10 (tiles false (n+1) []) (false::true::r))
      (R 10 (tiles false (n+1) []) (true::true::r)) := rfl
  have c := inward (n+1) [] (true::r)
  have d : Go core 2 (R 10 [] (true::tiles false (n+1) (true::r)))
      (frame (n+1) r) := rfl
  exact (((a.plus b).plus c).plus d).time (by omega)

def tail : Bits := [true,true,false,true,true,true]

lemma enter : run core (pair 14 3 2) 18=some (view (frame 0 tail)) := by
  have h : snap core 14 3 2 18=some (canonical (frame 0 tail)) := by decide +kernel
  rw [←view_trim]
  exact correct h

theorem orbit (n : ℕ) :
    run core (pair 14 3 2) (3*n*n+7*n+18)=some (view (frame n tail)) := by
  induction n with
  | zero => exact enter
  | succ n ih =>
    rw [show 3*(n+1)*(n+1)+7*(n+1)+18=3*n*n+7*n+18+(6*n+10) by ring,run_add,ih]
    exact iterate_sound (expand n tail)

theorem reject {k : ℕ} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}
    (h : Extends core M e) : ¬Valid M (e 14) z := by
  intro v
  obtain ⟨n,l,_,halt⟩ := upper v (p:=3) (q:=2) (by decide) (by decide) (.inr rfl)
  obtain ⟨j,t,_⟩ := after (v.stops l) halt (h.run (orbit n))
  omega

def pattern : Cube := ⟨none,some 52,some 41,some 23,some 43⟩

theorem exclude {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (t : w 20=52) (i : w 22=41) (j : w 24=23) (r : w 34=43) :
    ¬Valid (machine w) 14 z := by
  have u : (mask pattern (row w)).testBit (w 34).val=true := by
    rw [row,t,i,j,r]
    exact RMask64.atColumn (some 43) 43
  have a : Grow64.Contains core (machine (partialWord (fix .mid pattern))) := by decide +kernel
  exact reject (z:=z) (e:=id) (Grow64.transfer (covered (member h u)) a)

end Goldbach18.Zig66
#print axioms Goldbach18.Zig66.outward
#print axioms Goldbach18.Zig66.inward
#print axioms Goldbach18.Zig66.expand
#print axioms Goldbach18.Zig66.enter
#print axioms Goldbach18.Zig66.orbit
#print axioms Goldbach18.Zig66.reject
#print axioms Goldbach18.Zig66.exclude
