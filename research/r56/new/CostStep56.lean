import CostReader56
/-! Timed zipper paths. Each physical move is charged, including
the distinct lengths of the two routes to the same ordinary update. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Port56.Clock
variable {f : Plug} (c : Clock f)

theorem scan (n i : ℕ) (l r : Bits) :
    Go (board f) n (R (names (c.slot i)) l (one n r))
      (R (names (c.slot (i+n))) (one n l) r) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    have x := Go.stepR (c.on (c.slot i)) l (one n r)
    have y := x.plus (ih (i+1) (true::l))
    unfold one at y
    rw [rep_push,show i+1+n=i+(n+1) by omega,show 1+n=n+1 by omega] at y
    exact y

theorem front (a : ℕ) (l r : Bits) :
    Go (board f) (a+3) (input a l r)
      (R (names (c.slot a)) (one (a+3) (false::l)) (false::r)) := by
  have x := c.scan a 0 (one 3 (false::l)) (false::r)
  unfold one at x
  rw [Nat.zero_add,rep_add] at x
  exact ((beginTest f a l r).plus x).time (by omega)

theorem yes (a : ℕ) (l r : Bits) (h : c.passes (a+2)) :
    Go (board f) (a+2+2) (input a l r) (good a l r) := by
  have e := Go.stepR (c.accepts (c.slot a) h) (one (a+3) (false::l)) r
  exact (c.front a l r).plus e

theorem no (a : ℕ) (l r : Bits) (h : ¬c.passes (a+2)) :
    Go (board f) (2*(a+2)+4) (input a l r) (bad a l r) :=
  ((c.front a l r).plus (c.finish_no (c.slot a) a l r h)).time (by omega)

theorem both (a b : ℕ) (l r : Bits) (ha : c.passes (a+2)) (hb : c.passes (b+2)) :
    Go (board f) (4*(a+2+(b+2))+20)
      (pairTape 14 (a+2) (b+2) (false::l) (false::false::r))
      (pairTape 14 (a+2+(b+2)) 2 (false::l) r) := by
  have x := c.yes a (false::l) (one (b+3) (false::false::false::r)) ha
  have y := c.yes b (one (a+3) (false::false::l)) (false::false::r) hb
  exact ((x.plus y).plus (combined f (a+2) (b+2) l r)).time (by omega)

theorem first_no (a b : ℕ) (l r : Bits) (ha : ¬c.passes (a+2)) :
    Go (board f) (4*(a+2)+10)
      (pairTape 14 (a+2) (b+2) (false::l) r)
      (pairTape 14 (a+1) (b+3) (false::l) r) := by
  have x := c.no a (false::l) (one (b+3) (false::r)) ha
  have y := Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl)
    l (false::one (a+3) (false::one (b+3) (false::r)))
  exact ((x.plus y).plus (ordinary f (a+1) (b+2) l r)).time (by omega)

theorem second_no (a b : ℕ) (l r : Bits) (ha : c.passes (a+2)) (hb : ¬c.passes (b+2)) :
    Go (board f) (4*(a+2)+2*(b+2)+14)
      (pairTape 14 (a+2) (b+2) (false::l) r)
      (pairTape 14 (a+1) (b+3) (false::l) r) := by
  have x := c.yes a (false::l) (one (b+3) (false::r)) ha
  have y := c.no b (one (a+3) (false::false::l)) r hb
  have z := across f (a+2) (false::l) (false::one (b+3) (false::r))
  have e := Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl)
    l (false::one (a+3) (false::one (b+3) (false::r)))
  exact ((((x.plus y).plus z).plus e).plus (ordinary f (a+1) (b+2) l r)).time (by omega)

variable {p q : ℕ}
theorem merge (hp : 2≤p) (hq : 2≤q) (yesP : c.passes p) (yesQ : c.passes q) :
    run (board f) (pair 14 p q) (4*(p+q)+20)=some (pair 14 (p+q) 2) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  have x := iterate_sound (c.both a b [] [] yesP yesQ)
  rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at x

theorem first (hp : 2≤p) (hq : 2≤q) (noP : ¬c.passes p) :
    run (board f) (pair 14 p q) (4*p+10)=some (pair 14 (p-1) (q+1)) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  have x := iterate_sound (c.first_no a b [] [] noP)
  rwa [view_pairTape (allZero_cons allZero_nil) allZero_nil,
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at x

theorem second (hp : 2≤p) (hq : 2≤q) (yesP : c.passes p) (noQ : ¬c.passes q) :
    run (board f) (pair 14 p q) (4*p+2*q+14)=some (pair 14 (p-1) (q+1)) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  have x := iterate_sound (c.second_no a b [] [] yesP noQ)
  rwa [view_pairTape (allZero_cons allZero_nil) allZero_nil,
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at x

end Goldbach18.Port56.Clock
#print axioms Goldbach18.Port56.Clock.merge
#print axioms Goldbach18.Port56.Clock.first
#print axioms Goldbach18.Port56.Clock.second
