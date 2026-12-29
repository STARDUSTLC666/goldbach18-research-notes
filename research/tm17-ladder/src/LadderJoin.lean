import LadderPair
/-!
An autonomous two-unit advance after both prime tests. The truncated
test of n+2 always finds a non-trivial divisor when n is even. The
right-composite path is also described exactly. It starts a new search
on a smaller sum, with the old left part still on the tape.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Ladder
open Split (mark)
variable {p q a n e : ℕ}

def cap (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => if e+2 ∣ n then e+1 else cap n e

theorem capUnique (dv : a+1 ∣ n) (bd : a≤e)
    (last : ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) : cap n e=a := by
  induction e with
  | zero => rw [cap];omega
  | succ e ih =>
    rw [cap]
    split
    · rename_i b
      by_contra ne
      exact last _ (by omega) (by omega) b
    · rename_i b
      have ne : a≠e+1 := by intro h;rw [h] at dv;exact b dv
      exact ih (by omega) (fun d gt le => last d gt (by omega))

def resetTime (p q : ℕ) :=
  bothTime p q+2+trialCost q p+(cap (p+q+2) q+2*(p+q+2)+3)

def upTime (p q : ℕ) := resetTime p q+skipTime (p+q+1)

theorem reset (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (l r : Bits) :
    Go board (resetTime p q) (pair p q l (false::false::r)) (pair (p+q+1) 1 l r) := by
  have g := right hp hq.two_le l (false::false::r)
  rw [(test hq.two_le [] []).1.zero.mpr hq] at g
  have move : Go board 2 (gate q 0 (west p l) (false::false::r))
      (trial q p l (true::false::r)) := rfl
  obtain ⟨a,⟨dv,bd,high⟩,gateOut⟩ :=
    bounded q p (p+q+2) (by omega) l (true::false::r)
  have pos : 0<a := by
    have := hq.two_le
    by_contra! bad
    exact high 2 (by omega) (by omega) (by omega)
  have := hp.two_le
  rw [resetTime,capUnique dv bd high]
  exact ((g.plus move).plus gateOut).plus (bounce (by omega) pos (by omega) _ _)

theorem cross (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (l r : Bits) :
    Go board (upTime p q) (pair p q l (false::false::r)) (pair (p+q) 2 l r) := by
  have := hp.two_le
  exact (reset hp hq he l r).plus (skipOne (by omega) l r)

def missTime (p q : ℕ) := testTime p+(q+2)+downTime q

theorem rightComposite (hp : p.Prime) (hq : 3≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go board (missTime p q) (pair p q l (false::r)) (pair (q-1) 0 (west p l) r) := by
  have g := left hp.two_le q l (false::r)
  rw [(test hp.two_le [] []).1.zero.mpr hp] at g
  exact (g.plus (rightEntry p (by omega) _ _)).plus (lower hq bad _ _)

def dropTime (p q : ℕ) := missTime p q+downTime (q-1)+skipTime (q-2)
def row (n : ℕ) (l r : Bits) := pair (n-2) 2 l r

theorem drop (hp : p.Prime) (hq : 5≤q) (odd : ¬2 ∣ q) (bad : ¬q.Prime) (l r : Bits) :
    Go board (dropTime p q) (pair p q l (false::r)) (row (q-1) (west p l) r) := by
  have ne : ¬(q-1).Prime := by
    intro h
    exact (Nat.prime_def_lt'.mp h).2 2 (by decide) (by omega) (by omega)
  have g := rightComposite hp (by omega) bad l r
  have h := g.plus (leftComposite (by omega : 3≤q-1) ne 0 _ _)
  exact h.plus (skipOne (by omega : 3≤q-2) _ _)

end TM17.Ladder
#print axioms TM17.Ladder.reset
#print axioms TM17.Ladder.cross
#print axioms TM17.Ladder.rightComposite
#print axioms TM17.Ladder.drop
