import HatchBoot
/-! Append a fixed composite j. It forces the search to continue after
every valid pair. Varying j isolates the number of ordered representations
in the time taken to exhaust the row. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Hatch
open Split (mark testTime)
variable {n p q j : ℕ}

def tag (j : ℕ) (r : Bits) := false::one j (false::r)
def toll (j : ℕ) := (j+4)+testTime j+rewindTime j (mark j)

/-- The first successful pair survives as part of the left context during
the extra test. Rewinding past both separators restores the tag itself. -/
theorem bounce (hp : p.Prime) (hq : q.Prime) (hj : 2≤j) (bad : ¬j.Prime) (l r : Bits) :
    Go machine (bothTime p q + toll j + (q+4) + (p+4))
      (point p q l (tag j r)) (home p q l (tag j r)) := by
  obtain ⟨nz,bd⟩ := positive hj bad
  let x := one (p+1) (false::l)
  have a := success hp hq l (tag j r)
  have b := rightEntry q hj x r
  have c := (test hj (one (q+1) (false::x)) r).2
  have f := ((a.plus b).plus c).plus (rewind nz bd _ _)
  exact ((f.plus (cross q j x r)).plus (cross p q l (tag j r))).time (by unfold toll;omega)

def cost (p q : ℕ) :=
  if p.Prime then
    if q.Prime then bothTime p q+(q+4)+(p+4)+(p+10) else rightTime p q
  else leftTime p

def hit (p q : ℕ) := if p.Prime ∧ q.Prime then 1 else 0

theorem advance (hp : 2≤p) (hq : 2≤q) (hj : 2≤j) (bad : ¬j.Prime)
    (k : ℕ) (l r : Bits) :
    Go machine (cost p q + delay k + hit p q * toll j)
      (point p q (pad k l) (tag j r)) (point (p-1) (q+1) (pad k l) (tag j r)) := by
  by_cases a : p.Prime
  · by_cases b : q.Prime
    · simp only [cost,hit,a,b,ite_true,and_self,Nat.one_mul]
      exact ((bounce a b hj bad (pad k l) r).plus (retract hp q k l _)).time (by omega)
    simpa [cost,hit,a,b] using rightComposite a hq b k l (tag j r)
  simpa [cost,hit,a] using leftComposite hp a q k l (tag j r)

/-- Sum a quantity over all ordered candidates (p,q), ..., (2,p+q−2). -/
def across (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | 1,_ => 0
  | p+2,q => f (p+2) q + across f (p+1) (q+1)

def count (n : ℕ) := across hit (n-2) 2
def baseCost (n : ℕ) := across cost (n-2) 2

theorem fullRun (hp : 1≤p) (hq : 2≤q) (hj : 2≤j) (bad : ¬j.Prime)
    (k : ℕ) (l r : Bits) :
    Go machine (across cost p q + (p-1)*delay k + across hit p q * toll j)
      (point p q (pad k l) (tag j r)) (point 1 (p+q-1) (pad k l) (tag j r)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    match p with
    | 0 => omega
    | 1 =>
      rw [show 1+q-1=q by omega]
      simp only [across,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      rfl
    | p+2 =>
      have a := advance (by omega : 2≤p+2) hq hj bad k l r
      have b := ih (p+1) (by omega) (q:=q+1) (by omega) (by omega)
      rw [show p+1+(q+1)=p+2+q by omega] at b
      apply (a.plus b).time
      simp only [across]
      rw [Nat.add_mul,show p+2-1=p+1 by omega,Nat.succ_mul,show p+1-1=p by omega]
      omega

def totalTime (n k j : ℕ) := baseCost n + (n-3)*delay k + count n * toll j

theorem fullRow (hn : 4≤n) (hj : 2≤j) (bad : ¬j.Prime)
    (k : ℕ) (l r : Bits) :
    Go machine (totalTime n k j) (lane n (pad k l) (tag j r))
      (point 1 (n-1) (pad k l) (tag j r)) := by
  have a := fullRun (by omega : 1≤n-2) (by decide : 2≤2) hj bad k l r
  rw [show n-2+2=n by omega,show n-2-1=n-3 by omega] at a
  exact a

theorem hits (hp : 1≤p) (q : ℕ) : 0<across hit p q ↔ Remaining p q := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    match p with
    | 0 => omega
    | 1 =>
      refine iff_of_false (by rw [across];omega) ?_
      rintro ⟨a,b,ha,_,e,h⟩
      have := ha.two_le
      omega
    | p+2 =>
      rw [across,hit]
      by_cases yes : (p+2).Prime ∧ q.Prime
      · rw [ite_eq_left yes]
        exact iff_of_true (by omega) ⟨_,_,yes.1,yes.2,rfl,le_rfl⟩
      rw [ite_eq_right yes,Nat.zero_add,remove (by omega : 2≤p+2) yes]
      exact ih (p+1) (by omega) (by omega) (q+1)

theorem countPos (hn : 4≤n) : 0<count n ↔ Has n :=
  (hits (by omega : 1≤n-2) 2).trans (start hn)

theorem price4 : toll 4=44 := by decide +kernel
theorem price6 : toll 6=94 := by decide +kernel

theorem difference (n k : ℕ) :
    totalTime n k 6 = totalTime n k 4 + 50*count n := by
  unfold totalTime
  rw [price4,price6]
  omega

end TM17.Hatch
#print axioms TM17.Hatch.bounce
#print axioms TM17.Hatch.fullRow
#print axioms TM17.Hatch.countPos
#print axioms TM17.Hatch.difference
