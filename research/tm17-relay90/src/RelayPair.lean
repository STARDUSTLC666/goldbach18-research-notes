import RelayCore
/-! A failed trial moves each separator to its left two cells left.
If both trials succeed, a third field is created before that shift. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6500
namespace TM17.Relay
open Split (mark)
variable {p q z a : ℕ}

theorem firstShift (hp : 2≤p) (ha : 0<a) (le : a≤p) (q : ℕ) (l r : Bits) :
    Go table (a+2+5) (gate p a (false::l) (field q r))
      (march (p-2) l (field (q+2) r)) :=
  (inside ha le (false::l) (one q (false::r))).plus (cross hp l (field q r))

theorem lastShift (hp : 2≤p) (ha : 0<a) (le : a≤q) (l r : Bits) :
    Go table (a+4+q+5) (gate q a (back p l) (false::r))
      (pair (p-2) (q+2) l r) :=
  (outside ha le (back p l) r).plus (cross hp l (field q (false::r)))

theorem doubleShift (hp : 2≤p) (hq : 2≤q) (ha : 0<a) (le : a≤q)
    (z : ℕ) (l r : Bits) :
    Go table (a+2+5+(q-1)+5) (gate q a (back p l) (field z (false::r)))
      (triple (p-2) q (z+2) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  let x := false::back p l
  let y := false::field (z+2) (false::r)
  have g := inside ha le (back p l) (one z (false::false::r))
  have h := shift (one (k+1) x) (field z (false::r))
  have scan := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    (k+1) x y
  exact ((g.plus h).plus scan).plus (cross hp l (one (k+1) y))

theorem openThird (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go table (4+q+5) (gate q 0 (back p l) (false::false::false::r))
      (triple (p-2) (q+1) 1 l r) := by
  let x := false::back p l
  let y := false::field 1 (false::r)
  have pre : Go table 4 (gate q 0 (back p l) (false::false::false::r))
      (L 15 (one q x) y) := rfl
  have scan := Go.sweepL (show act table 15 true=some (true,false,15) from rfl) q x y
  exact (pre.plus scan).plus (cross hp l (one q y))

theorem closeThird (q z : ℕ) (l r : Bits) :
    Go table (16+(q+1+2+5)) (triple 1 q z l r) (pair (q+1) (z+2) l r) :=
  (fuse q l (field z (false::r))).plus
    (firstShift (p:=q+3) (a:=q+1) (by omega) (by omega) (by omega) z l (false::r))

def leftTime (p : ℕ) := leftCost p+(mark p+2+5)
def rightTime (p q : ℕ) := bothCost p q+(mark q+4+q+5)
def countTime (p q : ℕ) := bothCost p q+(mark q+2+5+(q-1)+5)
def makeTime (p q : ℕ) := bothCost p q+(4+q+5)

theorem badLeft (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (leftTime p) (march p l (field q r)) (march (p-2) l (field (q+2) r)) := by
  obtain ⟨ha,le⟩ := positive hp bad
  exact (left hp l (field q r)).plus (firstShift hp ha le q l r)

theorem badRight (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go table (rightTime p q) (pair p q l r) (pair (p-2) (q+2) l r) := by
  obtain ⟨ha,le⟩ := positive hq bad
  exact (right hp hq l (false::r)).plus (lastShift hp.two_le ha le l r)

theorem badMiddle (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (z : ℕ) (l r : Bits) :
    Go table (countTime p q) (triple p q z l r) (triple (p-2) q (z+2) l r) := by
  obtain ⟨ha,le⟩ := positive hq bad
  exact (right hp hq l (field z (false::r))).plus (doubleShift hp.two_le hq ha le z l r)

theorem accepted (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (makeTime p q) (pair p q l (false::false::r)) (triple (p-2) (q+1) 1 l r) := by
  have g := right hp hq.two_le l (false::false::false::r)
  rw [(test hq.two_le l r).1.zero.mpr hq] at g
  exact g.plus (openThird hp.two_le q l r)

theorem reject (hp : 3≤p) (hq : 3≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Run1 table (pair p q l r) (pair (p-2) (q+2) l r) := by
  by_cases pr : p.Prime
  · exact Run1.ofGo (by unfold rightTime;omega)
      (badRight pr (by omega) (fun e => bad ⟨pr,e⟩) l r)
  exact Run1.ofGo (by unfold leftTime;omega) (badLeft (by omega) pr q l (false::r))

end TM17.Relay
#print axioms TM17.Relay.badLeft
#print axioms TM17.Relay.badRight
#print axioms TM17.Relay.badMiddle
#print axioms TM17.Relay.accepted
#print axioms TM17.Relay.closeThird
#print axioms TM17.Relay.reject
