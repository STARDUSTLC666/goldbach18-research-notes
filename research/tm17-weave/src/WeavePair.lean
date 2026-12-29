import WeaveCore
/-! The two open slots are not needed during failed trials.
Adapted from RelayPair and RelayCycle, using the two-step shift. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace TM17.Weave
open Split (mark testTime)
variable (w : Wiring) {p q a : ℕ}

def leftTime (p : ℕ) := leftCost p+(mark p+2+2)
def rightTime (p q : ℕ) := bothCost p q+(mark q+4+q+2)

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
    (cross w (p:=p) (Nat.le_trans (by decide) hp.two_le) l (field q (false::r)))
  exact (right w hp hq l (false::r)).plus path

theorem reject (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Run1 (table w) (pair p q l r) (pair (p-1) (q+1) l r) := by
  by_cases pr : p.Prime
  · exact Run1.ofGo (by unfold rightTime;omega)
      (badRight w pr hq (fun e => bad ⟨pr,e⟩) l r)
  exact Run1.ofGo (by unfold leftTime;omega) (badLeft w hp pr q l r)

def front (p q : ℕ) (l r : Bits) :=
  R (k:=17) 14 (false::one (q+1) (false::back p l)) (false::r)
def signal (p q : ℕ) (l r : Bits) :=
  R (k:=17) 16 (false::true::false::one (q+1) (false::back p l)) (false::r)

theorem accepted (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table w) (bothCost p q+1) (pair p q l r) (front p q l r) := by
  have path := right w hp hq.two_le l (false::r)
  rw [(test w hq.two_le l r).1.zero.mpr hq] at path
  exact path.plus (show Go (table w) 1 (gate q 0 (back p l) (false::r)) (front p q l r) from rfl)

theorem confirmed (u : Option (Move 17)) (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table ⟨some (true,true,9),u⟩) (bothCost p q+3)
      (pair p q l (false::false::r)) (signal p q l r) :=
  (accepted ⟨some (true,true,9),u⟩ hp hq l (false::false::r)).plus (show
    Go (table ⟨some (true,true,9),u⟩) 2 (front p q l (false::false::r))
      (signal p q l r) from rfl)

theorem halt (p q : ℕ) (l r : Bits) :
    step (table stopWord) (view (signal p q l r))=none := rfl

def single (n : ℕ) (l r : Bits) :=
  L (k:=17) 15 (false::false::l) (field n (false::r))
def joinTime (q : ℕ) := 16+(q+1+4+(q+3))
def period (n : ℕ) := 7+(n-1)+testTime n+(mark n+4+n)

theorem joined (q : ℕ) (l r : Bits) :
    Go (table w) (joinTime q) (pair 1 q l r) (single (q+3) l r) :=
  (fuse w q l (false::r)).plus
    (outside w (n:=q+3) (a:=q+1) (by omega) (by omega) (false::l) r)

theorem repeatBlock {n : ℕ} (big : 4≤n) (even : 2∣n) (l r : Bits) :
    Go (table w) (period n) (single n l r) (single n l r) := by
  have bad : ¬n.Prime := fun e => (Nat.prime_def_lt'.mp e).2 2 (by omega) (by omega) even
  obtain ⟨ha,le⟩ := positive (by omega) bad
  have pre : Go (table w) (7+(n-1)) (single n l r) (trial n (false::l) (false::r)) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    let x := true::true::false::false::l
    let y := false::false::r
    have a1 : Go (table w) 7 (single (k+2) l r) (R 1 x (one (k+1) y)) := rfl
    exact a1.plus (Go.sweepR (show act (table w) 1 true=some (false,true,1) from rfl)
      (k+1) x y)
  have g := (test w (n:=n) (by omega) (false::l) (false::r)).2
  exact (pre.plus g).plus (outside w ha le (false::l) r)

theorem total : ∀ s : Fin 17, ∀ b, (act (table launchWord) s b).isSome=true := by decide +kernel

end TM17.Weave
#print axioms TM17.Weave.reject
#print axioms TM17.Weave.accepted
#print axioms TM17.Weave.confirmed
#print axioms TM17.Weave.repeatBlock
