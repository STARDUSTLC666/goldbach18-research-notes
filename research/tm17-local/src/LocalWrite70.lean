import Local70
/-! # Three write-back branches of the local table

The left branch works with an unrestricted suffix after the first
symbol of the second segment. The right branch restores exactly that
branch's G configuration. The successful branch shares the GHL and M
sweeps but crosses the joined first segment with K.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Local
open Wheel (passes)
variable {p q : ℕ}

/-- G1 H0 L1, then M1 repeated n−1 times, then M0. -/
theorem bounce (n : ℕ) (hn : 1≤n) (l r : Bits) :
    Go table (n+3) (R 6 (false::one n (false::l)) (true::r))
      (L 10 l (one n (false::true::true::r))) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  let t := false::true::true::r
  have start : Go table 3 (R 6 (false::one (m+1) (false::l)) (true::r))
      (L 12 (one m (false::l)) t) := rfl
  have back := Go.sweepL (show act table 12 true=some (true,false,12) from rfl)
    m (false::l) t
  have last : Go table 1 (L 12 (false::l) (one m t)) (L 10 l (one (m+1) t)) := rfl
  exact ((start.plus back).plus last).time (by omega)

/-- K returns to D just to the right of the zero on the left. -/
theorem rewind (n : ℕ) (l r : Bits) :
    Go table (n+1) (L 10 (one n (false::l)) r)
      (R 3 (false::l) (one n r)) := by
  have back := Go.sweepL (show act table 10 true=some (true,false,10) from rfl)
    n (false::l) r
  have last : Go table 1 (L 10 (false::l) (one n r)) (R 3 (false::l) (one n r)) := rfl
  exact back.plus last

/-- Common return from G in both rejection branches. -/
theorem turn (hp : 1≤p) (l r : Bits) :
    Go table (p+4) (R 6 (false::one p (false::false::l)) (true::r))
      (R 3 (false::l) (one p (false::true::true::r))) :=
  (bounce p hp (false::l) r).plus (rewind 0 l (one p (false::true::true::r)))

/-- Left rejection, even if there is no second unary word at all.
The two lists beyond cells −1 and p+2 are arbitrary and unchanged. -/
theorem localShift (hp : 2≤p) (bad : ¬passes p) (l r : Bits) :
    Go table (2*p+6) (R 3 (false::l) (one (p+1) (false::true::r)))
      (R 3 (false::l) (one p (false::true::true::r))) := by
  have first := scan p hp (false::l) (true::r)
  rw [outlet,ite_eq_right bad,decide_eq_false bad] at first
  exact (first.plus (turn (by omega) l r)).time (by omega)

theorem leftMiss (hp : 2≤p) (q : ℕ) (bad : ¬passes p) (l r : Bits) :
    Go table (2*p+6) (pairTape 3 p q l r) (pairTape 3 (p-1) (q+1) l r) := by
  unfold pairTape
  rw [Nat.sub_add_cancel (by omega : 1≤p)]
  exact localShift hp bad l (one q (false::r))

def firstStack (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def secondStack (p q : ℕ) (l : Bits) := one q (false::firstStack p l)

theorem twoTests (hp : 2≤p) (hq : 2≤q) (a : passes p) (l r : Bits) :
    Go table (p+q+4) (pairTape 3 p q l r)
      (R (outlet q) (decide (passes q)::secondStack p q l) r) := by
  have first := scan p hp (false::l) (one (q+1) (false::r))
  rw [outlet,ite_eq_left a,decide_eq_true a] at first
  have second := scan q hq (firstStack p l) r
  exact (first.plus second).time (by omega)

/-- G0 L0 and the leftward I sweep recover the original right segment. -/
theorem restore (hp : 1≤p) (q : ℕ) (l r : Bits) :
    Go table (q+6) (R 6 (false::secondStack p q l) (false::r))
      (R 6 (false::one p (false::false::l)) (one (q+1) (false::false::r))) := by
  have start : Go table 2 (R 6 (false::secondStack p q l) (false::r))
      (L 8 (secondStack p q l) (false::false::r)) := rfl
  have sweep := Go.sweepL (show act table 8 true=some (true,false,8) from rfl)
    q (false::firstStack p l) (false::false::r)
  have last : Go table 4 (L 8 (false::firstStack p l) (one q (false::false::r)))
      (R 6 (false::one p (false::false::l)) (one (q+1) (false::false::r))) := by
    obtain ⟨m,rfl⟩ : ∃ m,p=m+1 := ⟨p-1,by omega⟩
    rfl
  exact ((start.plus sweep).plus last).time (by omega)

theorem rightMiss (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : ¬passes q)
    (l r : Bits) :
    Go table (2*(p+q)+14) (pairTape 3 p q l (false::r))
      (pairTape 3 (p-1) (q+1) l (false::r)) := by
  have tests := twoTests hp hq a l (false::r)
  rw [outlet,ite_eq_right b,decide_eq_false b] at tests
  have back := restore (by omega : 1≤p) q l r
  have final := turn (by omega : 1≤p) l (one q (false::false::r))
  unfold pairTape
  rw [Nat.sub_add_cancel (by omega : 1≤p)]
  exact ((tests.plus back).plus final).time (by omega)

/-- In the promotion branch, D0 B0 I0 H1 E1 F0 reach G at the
beginning of the new two-bit suffix. The final K sweep joins the words. -/
theorem combine (p : ℕ) (hq : 1≤q) (l r : Bits) :
    Go table (p+q+11) (R 3 (true::secondStack p q l) (false::false::false::r))
      (pairTape 3 (p+q) 2 (false::l) r) := by
  have start : Go table 6
      (R 3 (true::secondStack p q l) (false::false::false::r))
      (R 6 (false::secondStack p q l) (true::true::false::r)) := by
    obtain ⟨m,rfl⟩ : ∃ m,q=m+1 := ⟨q-1,by omega⟩
    rfl
  let t := false::true::true::true::false::r
  have back := bounce q hq (firstStack p l) (true::false::r)
  have final := rewind (p+1) (false::l) (one q t)
  unfold one at final
  rw [rep_add,show p+1+q=p+q+1 by omega] at final
  exact ((start.plus back).plus final).time (by omega)

theorem bothPass (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : passes q)
    (l r : Bits) :
    Go table (2*(p+q)+15) (pairTape 3 p q l (false::false::false::r))
      (pairTape 3 (p+q) 2 (false::l) r) := by
  have tests := twoTests hp hq a l (false::false::false::r)
  rw [outlet,ite_eq_left b,decide_eq_true b] at tests
  exact (tests.plus (combine p (by omega) l r)).time (by omega)

end TM17.Local
#print axioms TM17.Local.localShift
#print axioms TM17.Local.leftMiss
#print axioms TM17.Local.rightMiss
#print axioms TM17.Local.bothPass
