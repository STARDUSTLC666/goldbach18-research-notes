import Binary66
/-! Two opposite sweeps over an alternating block, adding one tile per round.
The right suffix is arbitrary and is preserved exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 15000
namespace Goldbach18.Weave66
open Cross49 Patch60 Masks61 Change62 RMask64
open Zig64 (tiles push)

def core : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (some (false,true,17),some (true,true,6))
  | 6 => (some (false,false,11),some (false,true,7))
  | 7 => (some (false,false,10),some (true,true,8))
  | 8 => (some (false,false,9),some (true,true,7))
  | 9 => (some (true,false,15),some (true,false,9))
  | 10 => (some (false,true,6),some (true,false,11))
  | 11 => (some (false,false,1),some (true,false,12))
  | 12 => (some (false,false,11),some (true,false,10))
  | 14 => (none,some (true,true,0))
  | 15 => (some (false,true,14),none)
  | 17 => (some (true,true,10),none)
  | _ => (none,none)

lemma offset (n : ℕ) (r : Bits) :
    tiles false n (false::r)=false::tiles true n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::true::tiles false n (false::r)=false::true::false::tiles true n r
    rw [ih]

lemma forward (n : ℕ) (l r : Bits) :
    Go core (8*n) (R 10 l (false::tiles true n r))
      (R 10 (tiles true n l) (false::r)) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have x : Go core 8 (R 10 l (false::tiles true (n+1) r))
        (R 10 (true::false::l) (false::tiles true n r)) := rfl
    have h := x.plus (ih (true::(!true)::l))
    rw [push] at h
    exact h.time (by omega)

lemma backward (n : ℕ) (l r : Bits) :
    Go core (2*n) (L 11 (tiles true n l) r)
      (L 11 l (tiles false n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have x : Go core 2 (L 11 (tiles true (n+1) l) r)
        (L 11 (tiles true n l) (false::true::r)) := rfl
    have h := x.plus (ih (false::(!false)::r))
    rw [push] at h
    exact h.time (by omega)

def frame (n : ℕ) (l r : Bits) :=
  R (11 : Fin 18) l (false::false::tiles true n (false::r))

theorem expand (n : ℕ) (r : Bits) :
    Go core (10*n+10) (frame n [false,false] r) (frame (n+1) [] r) := by
  have a : Go core 3 (frame n [false,false] r)
      (R 10 [true,false,false] (false::tiles true n (false::r))) := rfl
  have b := forward n [true,!true,false] (false::r)
  rw [push] at b
  have c : Go core 5 (R 10 (tiles true (n+1) [false]) (false::false::r))
      (L 11 (tiles true (n+1) [false]) (false::false::r)) := rfl
  have d := backward (n+1) [false] (false::false::r)
  rw [offset] at d
  exact (((a.plus b).plus c).plus d).time (by omega)


def tail : Bits := [true,true,false,false,true,true,true,true]

lemma enter : run core (pair 14 2 3) 71=some (view (frame 2 [] tail)) := by
  have h : snap core 14 2 3 71=some (canonical (frame 2 [] tail)) := by decide +kernel
  rw [←view_trim]
  exact correct h

lemma roundStep (n : ℕ) (r : Bits) :
    run core (view (frame n [] r)) (10*n+10)=some (view (frame (n+1) [] r)) := by
  have h : view (frame n [false,false] r)=view (frame n [] r) :=
    Drift64.pad true 2 (frame n [] r)
  rw [←h]
  exact iterate_sound (expand n r)

theorem orbit (n : ℕ) :
    run core (pair 14 2 3) (5*n*n+25*n+71)=some (view (frame (2+n) [] tail)) := by
  induction n with
  | zero => exact enter
  | succ n ih =>
    rw [show 5*(n+1)*(n+1)+25*(n+1)+71=5*n*n+25*n+71+(10*(2+n)+10) by ring,
      run_add,ih]
    exact roundStep (2+n) tail

theorem reject {k : ℕ} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}
    (h : Extends core M e) : ¬Valid M (e 14) z := by
  intro v
  obtain ⟨n,t,_,halt⟩ := upper v (p:=2) (q:=3) (by decide) (by decide) (.inr rfl)
  have next : run M (pair (e 14) 2 3) (5*n*n+25*n+71)=some
      (lift e (view (frame (2+n) [] tail))) := h.run (orbit n)
  obtain ⟨j,w,_⟩ := after (v.stops t) halt next
  omega

def quad : Cube := ⟨some 45,some 27,some 5,some 45,none⟩

theorem bad {w : Word} {z : Fin 18} (h : w ∈ space (plan .one true true))
    (eq : RMask64.row w=(45,27,5,45)) : ¬Valid (machine w) 14 z := by
  have a : Grow64.Contains core (machine (partialWord (fix .one quad))) := by decide +kernel
  have b : (mask quad (row w)).testBit (w 34).val=true := by
    rw [eq]
    exact RMask64.whole (w 34)
  exact reject (e:=id) (z:=z) (Grow64.transfer (covered (member h b)) a)

end Goldbach18.Weave66
#print axioms Goldbach18.Weave66.forward
#print axioms Goldbach18.Weave66.backward
#print axioms Goldbach18.Weave66.expand
#print axioms Goldbach18.Weave66.orbit
#print axioms Goldbach18.Weave66.reject
#print axioms Goldbach18.Weave66.bad
