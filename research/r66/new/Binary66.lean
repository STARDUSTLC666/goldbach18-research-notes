import Zig64
/-! A binary counter growing to the left. The digits are swept in increasing
order of significance. Each full carry advances the blank frontier by one. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
namespace Goldbach18.Binary66
open Cross49 Patch60 Masks61 Change62 RMask64

def core : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (none,some (true,true,6))
  | 6 => (some (true,true,11),some (false,true,7))
  | 7 => (some (false,false,10),none)
  | 10 => (some (false,false,6),some (true,false,11))
  | 11 => (some (false,true,11),some (true,false,12))
  | 12 => (some (false,false,10),some (true,false,10))
  | 14 => (none,some (true,true,0))
  | _ => (none,none)

def ticks : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*ticks n+n+9

/-- First send the carry through the n nearest digits to reach the new
zero. Set it to one, return to the marker, repeat with the new one in
place, then erase that one as well. Both surrounding words are arbitrary. -/
theorem carry (n : ℕ) (b : Bool) (l r : Bits) :
    Go core (ticks n) (L 6 (zero n (b::l)) (false::false::true::r))
      (L 6 (b::l) (zero (n+2) (true::r))) := by
  induction n generalizing b l with
  | zero => rfl
  | succ n ih =>
    have a := ih false (b::l)
    unfold zero at a
    rw [rep_push] at a
    have c := Go.stepR (show act core 6 false=some (true,true,11) from rfl)
      (b::l) (zero (n+2) (true::r))
    have d := Go.sweepR (show act core 11 false=some (false,true,11) from rfl)
      (n+2) (true::b::l) (true::r)
    have f : Go core 3 (R 11 (zero (n+2) (true::b::l)) (true::r))
        (L 6 (zero n (true::b::l)) (false::false::true::r)) := rfl
    have g := ih true (b::l)
    have h : Go core 3 (L 6 (true::b::l) (zero (n+2) (true::r)))
        (L 6 (b::l) (zero (n+1+2) (true::r))) := rfl
    exact (((((a.plus c).plus d).plus f).plus g).plus h).time (by rw [ticks];omega)

theorem clock (n : ℕ) : ticks n+n+10=10*2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ticks,pow_succ]
    omega

def tail : Bits := false::one 8 []
def frame (n : ℕ) := L (6 : Fin 18) [false] (zero (n+2) (true::tail))

lemma enter : run core (pair 14 2 3) 19=some (view (frame 0)) := by
  have h : snap core 14 2 3 19=some (canonical (frame 0)) := by decide +kernel
  rw [←view_trim]
  exact correct h

lemma padded (n : ℕ) :
    view (L (6 : Fin 18) (zero n [false]) (false::false::true::tail)) =
      view (frame 0) := by
  have r : zero n []=List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      exact congrArg (List.cons false) ih
  unfold zero
  rw [rep_push]
  change view (R (6 : Fin 18) (zero n []) (false::false::false::true::tail))=_
  rw [r]
  exact Drift64.pad true n (frame 0)

theorem orbit (n : ℕ) :
    run core (pair 14 2 3) (10*2^n+9-n)=some (view (frame n)) := by
  have h := clock n
  rw [show 10*2^n+9-n=19+ticks n by omega,run_add,enter]
  change run core (view (frame 0)) (ticks n)=_
  rw [←padded n]
  exact iterate_sound (carry n false [] tail)

theorem reject {k : ℕ} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}
    (h : Extends core M e) : ¬Valid M (e 14) z := by
  intro v
  obtain ⟨n,t,_,halt⟩ := upper v (p:=2) (q:=3) (by decide) (by decide) (.inr rfl)
  have a : n≤ticks n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n _ => rw [ticks];omega
  have next : run M (pair (e 14) 2 3) (10*2^n+9-n)=some (lift e (view (frame n))) :=
    h.run (orbit n)
  obtain ⟨j,w,_⟩ := after (v.stops t) halt next
  have := clock n
  omega

def quad : Cube := ⟨some 48,some 25,some 47,some 41,none⟩

theorem bad {s : Start} {w : Word} {z : Fin 18} (h : w ∈ space (plan s true true))
    (eq : RMask64.row w=(48,25,47,41)) : ¬Valid (machine w) 14 z := by
  have a : Grow64.Contains core (machine (partialWord (fix s quad))) := by
    cases s <;> decide +kernel
  have b : (mask quad (row w)).testBit (w 34).val=true := by
    rw [eq]
    exact RMask64.whole (w 34)
  exact reject (e:=id) (z:=z) (Grow64.transfer (covered (member h b)) a)

end Goldbach18.Binary66
#print axioms Goldbach18.Binary66.carry
#print axioms Goldbach18.Binary66.clock
#print axioms Goldbach18.Binary66.orbit
#print axioms Goldbach18.Binary66.reject
#print axioms Goldbach18.Binary66.bad
