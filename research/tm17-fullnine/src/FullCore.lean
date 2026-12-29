import CapLine
/-!
A replacement controller for Cap17. The two full sweeps after a
right-side rejection restore the maximum trial bound for p−2.
The right tape includes an extra tail except when the marker is 2.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Nine
open Cap (entry entry_raw payload gate time)

def control : Cap.Hole
  | 3 => (none,some (false,false,13))
  | 13 => (some (true,true,13),some (false,false,15))
  | 14 => (some (true,true,7),none)
  | 15 => (some (false,false,16),some (true,false,15))
  | 16 => (some (false,true,3),some (true,false,3))
  | _ => (none,none)

abbrev machine := Cap.table (Cap.ctl control)

variable {p q a k : ℕ}

theorem first (hq : k+2≤q) (l r : Bits) :
    Go machine 4 (gate q (k+2) l r)
      (L 15 (one (q-k) (false::l)) (false::one k (false::r))) := by
  rw [show q-k=q-(k+2)+2 by omega]
  rfl

/-- The last 1 of p and its preceding two neighbors are distinguished.
Two zeros will mark the end of the next left trial. -/
theorem third (hp : 5≤p) (l r : Bits) :
    Go machine (p+1)
      (L 15 (false::one p (false::false::l)) r)
      (L 15 (false::false::l) (one (p-3) (false::false::true::false::r))) := by
  obtain ⟨x,rfl⟩ : ∃ x,p=x+5 := ⟨p-5,by omega⟩
  let y := false::false::true::false::r
  have h : Go machine 4 (L 15 (false::one (x+5) (false::false::l)) r)
      (L 15 (one (x+2) (false::false::l)) y) := rfl
  have g := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    (x+2) (false::false::l) y
  exact (h.plus g).time (by omega)

theorem refill (hp : 5≤p) (l r : Bits) :
    Go machine (p+1)
      (L 15 (false::false::l) (one (p-3) (false::false::r)))
      (entry (p-2) (p-3) l r) := by
  obtain ⟨x,rfl⟩ : ∃ x,p=x+5 := ⟨p-5,by omega⟩
  let u := false::true::false::l
  let v := false::false::r
  have h : Go machine 4 (L 15 (false::false::l) (one (x+2) v))
      (R 11 u (one (x+1) v)) := rfl
  have g := Go.sweepR (show act machine 11 true=some (true,true,11) from rfl) (x+1) u v
  have z : Go machine 1 (R 11 (one (x+1) u) v)
      (entry (x+5-2) (x+5-3) l r) := by
    rw [entry_raw (by omega) (by omega),show x+5-2-(x+5-3)=1 by omega]
    rfl
  exact ((h.plus g).plus z).time (by omega)

theorem restore (hp : 5≤p) (ha : 2≤a) (hq : a<q) (l r : Bits) :
    Go machine (2*p+(q-a)+8) (gate q a (one p (false::false::l)) r)
      (entry (p-2) (p-3) l (payload 0 (q-a+2) (one (a-2) (false::r)))) := by
  obtain ⟨k,rfl⟩ : ∃ k,a=k+2 := ⟨a-2,by omega⟩
  let x := false::one p (false::false::l)
  let y := false::one k (false::r)
  have f := first (show k+2≤q by omega) (one p (false::false::l)) r
  have g := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    (q-k) x y
  have back := ((f.plus g).plus (third hp l (one (q-k) y))).plus
    (refill hp l (true::false::one (q-k) y))
  rw [show q-(k+2)+2=q-k by omega]
  exact back.time (by omega)

end TM17.Nine
#print axioms TM17.Nine.first
#print axioms TM17.Nine.third
#print axioms TM17.Nine.refill
#print axioms TM17.Nine.restore
