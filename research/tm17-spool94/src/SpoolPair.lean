import SpoolCore
/-! A comparison reduces the first number by exactly one on either failure.
A success enters the outer O0 dispatcher. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace TM17.Spool
open Split (mark testTime)
variable {p q a : ℕ}

def leftTime (p : ℕ) := leftCost p+(mark p+2+2)
def rightTime (p q : ℕ) := bothCost p q+(mark q+4+q+2)

theorem badLeft (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (leftTime p) (pair p q l r) (pair (p-1) (q+1) l r) := by
  obtain ⟨ha,le⟩ := positive hp bad
  have path := (inside ha le l (one q (false::false::r))).plus
    (cross (p:=p) (by omega) l (field q (false::r)))
  exact (left hp l (field q (false::r))).plus path

theorem badRight (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go table (rightTime p q) (pair p q l r) (pair (p-1) (q+1) l r) := by
  obtain ⟨ha,le⟩ := positive hq bad
  have path := (outside ha le (back p l) r).plus
    (cross (p:=p) hp.two_le l (field q (false::r)))
  exact (right hp hq l (false::r)).plus path

theorem reject (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Run1 table (pair p q l r) (pair (p-1) (q+1) l r) := by
  by_cases pr : p.Prime
  · exact Run1.ofGo (by unfold rightTime;omega)
      (badRight pr hq (fun e => bad ⟨pr,e⟩) l r)
  exact Run1.ofGo (by unfold leftTime;omega) (badLeft hp pr q l r)

def front (p q : ℕ) (l r : Bits) :=
  R (k:=17) 14 (false::one (q+1) (false::back p l)) (false::r)
theorem accepted (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (bothCost p q+1) (pair p q l r) (front p q l r) := by
  have path := right hp hq.two_le l (false::r)
  rw [(test hq.two_le l r).1.zero.mpr hq] at path
  exact path.plus (show Go table 1 (gate q 0 (back p l) (false::r)) (front p q l r) from rfl)


end TM17.Spool
#print axioms TM17.Spool.reject
#print axioms TM17.Spool.accepted
