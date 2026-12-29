import RibbonFeed
/-! On the blank tape the same controller initializes its first probe,
then repeatedly reconstructs the next trial from the marked quotient.
No candidate list or nonzero cell is assumed on this orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Ribbon.Auto

def trial (n : ℕ) (r : Bits) : Tape 16 :=
  R 1 (zero (n-1) [true,true,false]) (false::r)

def point (n : ℕ) := view (trial n [])

theorem padR (n : ℕ) (r : Bits) (h : AllZero r) : view (trial n r)=point n := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc _ => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact (h j).trans (allZero_nil j).symm

theorem boot : run machine (blank 0) 16=some (point 3) := by
  rw [←view_vacant]
  exact iterate_sound (show Go machine 16 (vacant 0) (trial 3 []) from rfl)

def cap (n : ℕ) (r : Bits) : Tape 16 :=
  R 3 (one (n+1) [false]) (false::false::false::r)

def exitT (n a : ℕ) (r : Bits) := QueueColor.gate code ids n a [] r

variable {n a : ℕ}

theorem rebuild (n : ℕ) (r : Bits) :
    Go machine (2*n+12) (cap n r) (trial (n+2) r) := by
  have top : Go machine 3 (cap n r) (L 15 (one (n+3) [false]) (false::r)) := rfl
  have turn := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    (n+3) [false] (false::r)
  have jump : Go machine 5 (L 15 [false] (one (n+3) (false::r)))
      (R 1 [true,true,false] (one (n+1) (false::r))) := by
    rfl
  have move := Go.sweepR (show act machine 1 true=some (false,true,1) from rfl)
    (n+1) [true,true,false] (false::r)
  have u := ((top.plus turn).plus jump).plus move
  unfold trial
  rw [show n+2-1=n+1 by omega]
  exact u.time (by omega)

theorem repair (k : ℕ) (h : k+1≤n) (r : Bits) :
    Go machine (k+3) (exitT n (k+1) (false::false::false::false::r)) (cap (n+2) r) := by
  let l := one (n-(k+1)) [false]
  let t := false::false::false::false::false::r
  have start : Go machine 1 (exitT n (k+1) (false::false::false::false::r))
      (R 0 (one 2 l) (one k t)) := rfl
  have sweep := Go.sweepR (show act machine 0 true=some (true,true,0) from rfl) k (one 2 l) t
  have endStep : Go machine 2 (R 0 (one k (one 2 l)) t)
      (R 3 (one 2 (one k (one 2 l))) (false::false::false::r)) := rfl
  have u := (start.plus sweep).plus endStep
  unfold l one at u
  rw [rep_add,rep_add,rep_add,show 2+k+2+(n-(k+1))=n+2+1 by omega] at u
  exact u.time (by omega)

theorem probe (hn : 2≤n) (r : Bits) :
    Go machine (Split.testTime n) (trial n r) (exitT n (Split.mark n) r) := by
  have h := (QueueColor.test rules hn [] r).2
  unfold QueueColor.trial at h
  rw [show n-2+1=n-1 by omega] at h
  exact h

def next (n : ℕ) := if n.Prime then n+2 else n+4
def cost (n : ℕ) := Split.testTime n + (if n.Prime then 2*n+12 else 2*n+Split.mark n+18)

theorem advance (hn : 2≤n) : run machine (point n) (cost n)=some (point (next n)) := by
  obtain ⟨mark,_⟩ := QueueColor.test rules hn [] []
  unfold cost next
  by_cases good : n.Prime
  · rw [ite_eq_left good,ite_eq_left good]
    have path := probe hn [false,false]
    rw [mark.zero.mpr good] at path
    rw [←padR n [false,false] (allZero_cons (allZero_cons allZero_nil))]
    exact iterate_sound (path.plus (rebuild n []))
  have nz : Split.mark n≠0 := fun e => good (mark.zero.mp e)
  obtain ⟨k,e⟩ : ∃ k,Split.mark n=k+1 := ⟨Split.mark n-1,by omega⟩
  have small := mark.proper
  have path := probe hn [false,false,false,false]
  rw [e] at path
  have route := path.plus ((repair k (n:=n) (by omega) []).plus (rebuild (n+2) []))
  rw [ite_eq_right good,ite_eq_right good,←padR n [false,false,false,false]
    (allZero_cons (allZero_cons (allZero_cons (allZero_cons allZero_nil))))]
  exact iterate_sound (route.time (by omega))

end TM17.Ribbon.Auto
#print axioms TM17.Ribbon.Auto.boot
#print axioms TM17.Ribbon.Auto.probe
#print axioms TM17.Ribbon.Auto.advance
