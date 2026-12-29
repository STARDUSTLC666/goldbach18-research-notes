import RungDrain
/-! The success dispatcher enters the trial counter at residue one,
modulus two. Every odd q returns to residue one. The ordinary outside
handler then moves the seam one more cell, starting the next row. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
namespace TM17.Rung
open TwigColor (counter)
variable {p q : ℕ}

def weaveTime (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 2*(s+1)+9 + (2*(s+1+0)+7) + weaveTime (s+2) d

theorem alternate (d s : ℕ) (l r : Bits) :
    Go table (weaveTime s d) (counter code labels 1 0 s (2*d) l r)
      (counter code labels 1 0 (s+2*d) 0 l r) := by
  induction d generalizing s with
  | zero => rw [weaveTime, Nat.mul_zero, Nat.add_zero];rfl
  | succ d ih =>
    have a := TwigColor.wrap rules 1 s (2*d+1) l r
    have b := TwigColor.increment rules 0 0 (s+1) (2*d) l r
    rw [show 2*(d+1)=2*d+1+1 by omega, show s+(2*d+1+1)=s+2+2*d by omega]
    exact (a.plus b).plus (ih (s+2))

def forceTime (q : ℕ) := 4+weaveTime 1 ((q-1)/2)+(q+3)
theorem force (odd : q%2=1) (p : ℕ) (l r : Bits) :
    Go table (forceTime q) (front p q l (false::false::r))
      (gate (q+2) 1 (back p l) (false::r)) := by
  let d := (q-1)/2
  have eq : q=2*d+1 := by unfold d;omega
  have init : Go table 4 (front p q l (false::false::r))
      (counter code labels 1 0 1 (2*d) (back p l) (false::r)) := by
    rw [eq]
    rfl
  have g := init.plus (alternate d 1 (back p l) (false::r))
  rw [show 1+2*d=q by omega] at g
  have tail := TwigColor.found rules 1 q (back p l) (false::r)
  rw [show 1+q+1=q+2 by omega] at tail
  unfold forceTime
  exact g.plus tail

def turnTime (q : ℕ) := forceTime q+(1+4+(q+2))+2
theorem turn (hp : 2≤p) (odd : q%2=1) (l r : Bits) :
    Go table (turnTime q) (front p q l (false::false::r))
      (pair (p-1) (q+3) l r) := by
  have h := force odd p l r
  have a := outside (a:=1) (n:=q+2) (by omega) (by omega) (back p l) r
  exact (h.plus a).plus (cross hp l (field (q+2) (false::r)))

theorem rise (hp : p.Prime) (hq : q.Prime) (odd : q%2=1) (l r : Bits) :
    Go table (bothCost p q+1+turnTime q) (pair p q l (false::false::r))
      (pair (p-1) (q+3) l r) :=
  (accepted hp hq l (false::false::r)).plus (turn hp.two_le odd l r)

end TM17.Rung
#print axioms TM17.Rung.alternate
#print axioms TM17.Rung.force
#print axioms TM17.Rung.rise
