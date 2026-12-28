import BootCore60
/-! Retain the R57 wheel with ten controller states. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
namespace Goldbach18.Compact60
def rows : Plug
  | 6 => (some (false,true,14),some (false,true,7))    -- G
  | 7 => (some (false,false,10),some (true,true,8))   -- H
  | 8 => (some (false,false,9),some (true,true,7))    -- I
  | 10 => (some (true,true,15),some (true,false,11))  -- K
  | 11 => (some (true,true,13),some (true,false,12))  -- L
  | 12 => (some (true,true,13),some (true,false,10))  -- M
  | 13 => (some (false,true,14),some (true,true,13))  -- N
  | _ => (none,none)
abbrev tm := board rows
abbrev sieve := Port56.Wheel57.sieve


def evenSlot (j : ℕ) : Fin 17 := if j%2=0 then 7 else 8
def thirdSlot (j : ℕ) : Fin 17 := if j%3=0 then 10 else if j%3=1 then 11 else 12

theorem zig (n i : ℕ) (l r : Bits) :
    Go tm n (R (evenSlot i) l (one n r))
      (R (evenSlot (i+n)) (one n l) r) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    have h : act tm (evenSlot i) true=some (true,true,evenSlot (i+1)) := by
      unfold evenSlot
      split_ifs <;> first | rfl | omega
    have v := (Go.stepR h l (one n r)).plus (ih (i+1) (true::l))
    unfold one at v
    rw [rep_push,show i+1+n=i+(n+1) by omega] at v
    exact v.time (by omega)

theorem zag (n i : ℕ) (l r : Bits) :
    Go tm n (L (thirdSlot i) (one n l) r)
      (L (thirdSlot (i+n)) l (one n r)) := by
  induction n generalizing i r with
  | zero => rfl
  | succ n ih =>
    have h : act tm (thirdSlot i) true=some (true,false,thirdSlot (i+1)) := by
      unfold thirdSlot
      split_ifs <;> first | rfl | omega
    have v := (Go.stepL h (one n l) r).plus (ih (i+1) (true::r))
    unfold one at v
    rw [rep_push,show i+1+n=i+(n+1) by omega] at v
    exact v.time (by omega)

def wing (l : Bits) := false::one 3 (false::l)
theorem forwardMark (n : ℕ) (l r : Bits) :
    Go tm (1+n) (start (n+1) l r)
      (R (evenSlot n) (one n (wing l)) (false::r)) := by
  have x : Go tm 1 (start (n+1) l r) (R (evenSlot 0) (wing l) (one n (false::r))) := rfl
  have y := zig n 0 (wing l) (false::r)
  rw [Nat.zero_add] at y
  exact x.plus y

theorem rightEven (n : ℕ) (l r : Bits) (h : n%2 ≠ 0) :
    Go tm (2*n+7) (start (n+1) l r) (bad (n+1) l r) := by
  have v := forwardMark n l r
  rw [evenSlot,ite_eq_right h] at v
  have b := Go.stepL (show act tm 8 false=some (false,false,9) from rfl)
    (one n (wing l)) r
  have c := Go.sweepL (show act tm 9 true=some (true,false,9) from rfl)
    n (wing l) (false::r)
  have e : Go tm 5 (L 9 (wing l) (one n (false::r))) (bad (n+1) l r) := rfl
  exact (((v.plus b).plus c).plus e).time (by omega)

theorem backwardMark (n : ℕ) (l r : Bits) (h : n%2 = 0) :
    Go tm (1+n+1+n) (start (n+1) l r)
      (L (thirdSlot n) (wing l) (one n (false::r))) := by
  have v := forwardMark n l r
  rw [evenSlot,ite_eq_left h] at v
  have b := Go.stepL (show act tm 7 false=some (false,false,10) from rfl)
    (one n (wing l)) r
  have c := zag n 0 (wing l) (false::r)
  rw [Nat.zero_add] at c
  exact (v.plus b).plus c

theorem rightThird (n : ℕ) (l r : Bits)
    (h : (n+1)%2=0) (g : (n+1)%3=0) :
    Go tm (2*(n+1)+9) (start (n+1+1) l r) (bad (n+1+1) l r) := by
  have v := backwardMark (n+1) l r h
  rw [thirdSlot,ite_eq_left g] at v
  have b : Go tm 7 (L 10 (wing l) (one (n+1) (false::r))) (bad (n+1+1) l r) := rfl
  exact (v.plus b).time (by omega)

theorem clear (n : ℕ) (l r : Bits) (h : n%2=0) (g : n%3≠0) :
    Go tm (3*n+4) (start (n+1) l r) (good (n+1) l r) := by
  have v := backwardMark n l r h
  have e : act tm (thirdSlot n) false=some (true,true,13) := by
    unfold thirdSlot
    rw [ite_eq_right g]; split_ifs <;> rfl
  have b := Go.stepR e (one 3 (false::l)) (one n (false::r))
  have c := Go.sweepR (show act tm 13 true=some (true,true,13) from rfl)
    n (one 4 (false::l)) (false::r)
  have d := Go.stepR (show act tm 13 false=some (false,true,14) from rfl)
    (one n (one 4 (false::l))) r
  have t := (((v.plus b).plus c).plus d)
  unfold one at t
  rw [rep_add] at t
  exact t.time (by omega)

theorem works : Test rows sieve where
  yes a l r h := by
    cases a with
    | zero => exact ⟨1,rfl⟩
    | succ n =>
      by_cases e : n=0
      · subst n; exact ⟨4,rfl⟩
      unfold sieve Port56.Wheel57.sieve at h
      exact Run.ofGo (clear n l r (by omega) (by omega))
  no a l r h := by
    unfold sieve Port56.Wheel57.sieve at h
    cases a with
    | zero => omega
    | succ n =>
      by_cases e : n%2=0
      · cases n with
        | zero => omega
        | succ n => exact Run.ofGo (rightThird n l r e (by omega))
      exact Run.ofGo (rightEven n l r e)


theorem allPrimes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches tm (pair 14 p q) (pair 14 (p+q) 2) :=
  (works.updates p q hp.two_le hq.two_le).1
    ⟨Port56.Wheel57.faithful hp,Port56.Wheel57.faithful hq⟩

theorem through24 {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (lp : p≤24) (lq : q≤24) :
    (p.Prime ∧ q.Prime → reaches tm (pair 14 p q) (pair 14 (p+q) 2)) ∧
    (¬(p.Prime ∧ q.Prime) → reaches tm (pair 14 p q) (pair 14 (p-1) (q+1))) := by
  have t := works.updates p q hp hq
  unfold sieve at t
  rwa [Port56.Wheel57.correct hp (by omega),Port56.Wheel57.correct hq (by omega)] at t

def seed := R (10 : Fin 17) [false,true,true,true,false,false] (zero 4 [])

theorem shortSeed : run tm (view seed) 24=some (pair 14 2 2) := by
  have h : Go tm 24 seed (pairTape 14 2 2 [false] []) := rfl
  have t := iterate_sound h
  rwa [view_pairTape (allZero_cons allZero_nil) allZero_nil] at t

theorem boundary (q : ℕ) : run tm (pair 14 1 q) 8=some (output 0 (q+1)) :=
  unit rows q

end Goldbach18.Compact60
#print axioms Goldbach18.Compact60.works
#print axioms Goldbach18.Compact60.allPrimes
#print axioms Goldbach18.Compact60.through24
#print axioms Goldbach18.Compact60.shortSeed
#print axioms Goldbach18.Compact60.boundary
