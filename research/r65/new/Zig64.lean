import Grow64
import Drift64
/-! An alternating block grows by one copy of 01 at each return to K.
The entrance from C(3,2) uses no G0 move. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
namespace Goldbach18.Zig64
open Cross49 Patch60 Masks61 Change62 RMask64

def core : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (none,some (true,true,6))
  | 5 => (none,some (false,false,17))
  | 6 => (none,some (false,true,7))
  | 7 => (some (false,false,10),none)
  | 10 => (some (false,false,12),some (true,false,11))
  | 11 => (some (false,true,5),some (true,false,12))
  | 12 => (some (true,true,11),some (true,false,10))
  | 14 => (none,some (true,true,0))
  | 17 => (some (false,true,12),none)
  | _ => (none,none)

def tiles (a : Bool) : ℕ → Bits → Bits
  | 0,r => r
  | n+1,r => a::(!a)::tiles a n r

lemma push (a : Bool) (n : ℕ) (r : Bits) :
    tiles a n (a::(!a)::r) = tiles a (n+1) r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tiles,ih];rfl

lemma outward (n : ℕ) (l r : Bits) :
    Go core (4*n) (R 11 l (tiles false n r)) (R 11 (tiles true n l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have a : Go core 4 (R 11 l (tiles false (n+1) r))
        (R 11 (true::false::l) (tiles false n r)) := rfl
    have g := a.plus (ih (true::(!true)::l))
    rw [push] at g
    exact g.time (by omega)

lemma inward (n : ℕ) (l r : Bits) :
    Go core (2*n) (R 10 (tiles true n l) (false::r))
      (R 10 l (tiles false n (false::r))) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have a : Go core 2 (R 10 (tiles true (n+1) l) (false::r))
        (R 10 (tiles true n l) (false::(!false)::false::r)) := rfl
    have g := a.plus (ih ((!false)::false::r))
    rw [push] at g
    exact g.time (by omega)

def frame (n : ℕ) (l r : Bits) := R (10 : Fin 18) l (tiles false (n+1) (true::r))

theorem expand (n : ℕ) (r : Bits) :
    Go core (6*n+10) (frame n [false,false] r) (frame (n+1) [] r) := by
  have a : Go core 2 (frame n [false,false] r)
      (R 11 [true,!true] (tiles false (n+1) (true::r))) := rfl
  have b := outward (n+1) [true,!true] (true::r)
  rw [push] at b
  have c : Go core 2 (R 11 (tiles true (n+1+1) []) (true::r))
      (R 10 (tiles true (n+1) []) (false::(!false)::true::r)) := rfl
  have d := inward (n+1) [] ((!false)::true::r)
  rw [push] at d
  exact (((a.plus b).plus c).plus d).time (by omega)

def tail : Bits := [true,true,false,false,true,true,true]

lemma enter : run core (pair 14 3 2) 12=some (view (frame 0 [] tail)) := by
  have h : snap core 14 3 2 12=some (canonical (frame 0 [] tail)) := by decide +kernel
  rw [←view_trim]
  exact correct h

lemma returnStep (n : ℕ) (r : Bits) :
    run core (view (frame n [] r)) (6*n+10)=some (view (frame (n+1) [] r)) := by
  have h : view (frame n [false,false] r)=view (frame n [] r) :=
    Drift64.pad true 2 (frame n [] r)
  rw [←h]
  exact iterate_sound (expand n r)

theorem orbit (n : ℕ) :
    run core (pair 14 3 2) (3*n*n+7*n+12)=some (view (frame n [] tail)) := by
  induction n with
  | zero => exact enter
  | succ n ih =>
    rw [show 3*(n+1)*(n+1)+7*(n+1)+12=3*n*n+7*n+12+(6*n+10) by ring,run_add,ih]
    exact returnStep n tail

theorem reject {k : ℕ} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}
    (h : Extends core M e) : ¬Valid M (e 14) z := by
  intro v
  obtain ⟨n,l,_,halt⟩ := upper v (p:=3) (q:=2) (by decide) (by decide) (.inr rfl)
  have next : run M (pair (e 14) 3 2) (3*n*n+7*n+12)=some
      (lift e (view (frame n [] tail))) := h.run (orbit n)
  obtain ⟨j,t,_⟩ := after (v.stops l) halt next
  omega

def special : Cube := ⟨none,some 49,some 23,some 48,some 51⟩

theorem mid {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (hk : w 20=49) (hl : w 22=23) (hm : w 24=48) (hr : w 34=51) :
    ¬Valid (machine w) 14 z := by
  have a : Grow64.Contains core (machine (partialWord (fix .mid special))) := by decide +kernel
  have b : (mask special (row w)).testBit (w 34).val=true := by
    simp only [row,hk,hl,hm,hr]
    have c : ∀ v : Digit, (mask special (v,49,23,48)).testBit 51=true := by decide +kernel
    exact c _
  exact reject (e:=id) (z:=z) (Grow64.transfer (covered (member h b)) a)

end Goldbach18.Zig64
#print axioms Goldbach18.Zig64.expand
#print axioms Goldbach18.Zig64.orbit
#print axioms Goldbach18.Zig64.reject
#print axioms Goldbach18.Zig64.mid
