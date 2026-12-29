import BraidCore
/-! A comparison reduces the first number by exactly one on either failure.
A success plants a one in the first exterior cell. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace TM17.Braid
open Split (mark testTime)
variable (w : Wiring) {p q a : ℕ}

def leftTime (p : ℕ) := leftCost p+(mark p+2+5)
def rightTime (p q : ℕ) := bothCost p q+(mark q+4+q+5)

theorem badLeft (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table w) (leftTime p) (pair p q l r) (pair (p-1) (q+1) l r) := by
  obtain ⟨ha,le⟩ := positive hp bad
  have path := (inside w ha le (false::l) (one q (false::false::r))).plus
    (cross w (p:=p) (by omega) l (field q (false::r)))
  exact (left w hp l (field q (false::r))).plus path

theorem badRight (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (table w) (rightTime p q) (pair p q l r) (pair (p-1) (q+1) l r) := by
  obtain ⟨ha,le⟩ := positive hq bad
  have path := (outside w ha le (back p l) r).plus
    (cross w (p:=p) hp.two_le l (field q (false::r)))
  exact (right w hp hq l (false::r)).plus path

theorem reject (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Run1 (table w) (pair p q l r) (pair (p-1) (q+1) l r) := by
  by_cases pr : p.Prime
  · exact Run1.ofGo (by unfold rightTime;omega)
      (badRight w pr hq (fun e => bad ⟨pr,e⟩) l r)
  exact Run1.ofGo (by unfold leftTime;omega) (badLeft w hp pr q l r)

def front (p q : ℕ) (l r : Bits) :=
  R (k:=17) 14 (false::one (q+1) (false::back p l)) (false::r)
theorem accepted (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table w) (bothCost p q+1) (pair p q l r) (front p q l r) := by
  have path := right w hp hq.two_le l (false::r)
  rw [(test w hq.two_le l r).1.zero.mpr hq] at path
  exact path.plus (show Go (table w) 1 (gate q 0 (back p l) (false::r)) (front p q l r) from rfl)


def tag (p q : ℕ) (l r : Bits) :=
  L (k:=17) 4 (false::one (q+1) (false::back p l)) (true::r)
theorem planted (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table w) (bothCost p q+1+1) (pair p q l r) (tag p q l r) :=
  (accepted w hp hq l r).plus
    (show Go (table w) 1 (front p q l r) (tag p q l r) from rfl)

def drain (q : ℕ) (l r : Bits) :=
  R (k:=17) 16 (true::true::false::false::l) (false::field q (false::r))

theorem limit (q : ℕ) (l r : Bits) :
    Go (table w) 6 (pair 1 q l r) (drain q l r) := rfl

theorem halt (q : ℕ) (l r : Bits) :
    step (table stopWord) (view (drain q l r))=none := rfl

theorem total : ∀ s : Fin 17, ∀ b, (act (table launchWord) s b).isSome=true := by decide +kernel

end TM17.Braid
#print axioms TM17.Braid.reject
#print axioms TM17.Braid.planted
#print axioms TM17.Braid.limit
