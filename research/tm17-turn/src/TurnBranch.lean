import TurnZero
/-! Two alternative assignments. With direct dispatch E0 is unreachable.
With detection, C0 checks the first cell to the right of the old split. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
namespace TM17.Turn.Branch
open Split (mark Marker testTime)

abbrev Hole := Option (Move 17)

/-- Set detect to true to dispatch at the far-right blank on failure. -/
def machine (detect : Bool) (e : Hole) : Machine 17
  | 2 => (some (true,detect,4),some (true,true,2))
  | 4 => (e,if detect then some (true,false,14) else some (false,false,15))
  | 9 => (some (false,true,8),some (false,false,if detect then 15 else 16))
  | 15 => (if detect then some (false,false,16) else some (false,true,8),some (true,false,15))
  | 16 => (some (!detect,true,3),if detect then some (true,true,10) else some (true,false,16))
  | s => table s

abbrev direct := machine false
abbrev sensor := machine true
variable (d : Bool) (e : Hole) {p q n : ℕ}

theorem rules : QueueColor.Rules code labels (machine d e) := by constructor <;> rfl

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go (machine d e) (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test (rules d e) hn l r

theorem leftPrime (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go (machine d e) (probe p q) (point p q l r) (trial q (back p l) r) := by
  obtain ⟨u,t⟩ := test d e hp.two_le (false::l) (one (q+1) (false::r))
  rw [u.zero.mpr hp] at t
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go (machine d e) 7 (gate p 0 (false::l) (one (k+2+1) (false::r)))
      (R 1 x (one (k+1) (false::r))) := rfl
  have scan := Go.sweepR (show act (machine d e) 1 true=some (false,true,1) from rfl)
    (k+1) x (false::r)
  exact (t.plus st).plus scan

theorem twoPrimes (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (machine d e) (both p q) (point p q l (false::false::r)) (accepted p q l r) := by
  obtain ⟨u,t⟩ := test d e hq.two_le (back p l) (false::false::r)
  rw [u.zero.mpr hq] at t
  exact (leftPrime d e hp hq.two_le l _).plus t

theorem toEnd (n a : ℕ) (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go (machine d e) a (gate n a l r)
      (R 2 (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  let x := one (n-(b+1)+2) (false::l)
  let y := false::r
  have pre : Go (machine d e) 1 (gate n (b+1) l r) (R 2 x (one b y)) := rfl
  have scan := Go.sweepR (show act (machine d e) 2 true=some (true,true,2) from rfl)
    b x y
  change Go (machine d e) b (R 2 x (one b y))
    (R 2 (one b (one (n-(b+1)+2) (false::l))) y) at scan
  unfold one at scan
  rw [rep_add, show b+(n-(b+1)+2)=n+1 by omega] at scan
  exact (pre.plus scan).time (by omega)

def extra (d : Bool) := if d then 6 else 0

theorem turn (n a : ℕ) (hn : 3≤n) (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go (machine d e) (turnCost n a+extra d)
      (gate n a (false::l) (true::r)) (trial (n-1) (false::l) (true::true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  let x := false::false::l
  let y := false::true::true::r
  have pre := toEnd d e (k+2) a ha le (false::l) (true::r)
  have shift : Go (machine d e) (if d then 4 else 2)
      (R 2 (one (k+3) x) (false::true::r))
      (L 15 (one (k+2) x) y) := by cases d <;> rfl
  have rev := Go.sweepL (show act (machine d e) 15 true=some (true,false,15) from rfl)
    (k+2) x y
  have post : Go (machine d e) (if d then 9 else 5) (L 15 x (one (k+2) y))
      (R 1 (true::true::x) (one k y)) := by
    cases d <;> cases k <;> first | rfl | omega
  have clear := Go.sweepR (show act (machine d e) 1 true=some (false,true,1) from rfl)
    k (true::true::x) y
  exact ((((pre.plus shift).plus rev).plus post).plus clear).time
    (by unfold turnCost extra;cases d <;> simp <;> omega)

theorem skip (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (machine d e) (testTime p+(turnCost p (mark p)+extra d))
      (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨m,g⟩ := test d e (show 2≤p by omega) (false::l) (one (q+1) (false::r))
  have nz : mark p≠0 := fun z => bad (m.zero.mp z)
  have le := m.proper
  exact g.plus (turn d e p (mark p) hp (by omega) (by omega) _ _)

end TM17.Turn.Branch
#print axioms TM17.Turn.Branch.twoPrimes
#print axioms TM17.Turn.Branch.turn
#print axioms TM17.Turn.Branch.skip
