import SeedBoard57
/-! Check parity without touching the second block. On success, replace
the separator and the preceding bit on the returning sweep. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
namespace Goldbach18.Seed57.Fast

lemma alternate (m : ℕ) (l r : Bits) :
    Go board28 (2*m) (R 25 l (one (2*m) r)) (R 25 (one (2*m) l) r) := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    have first : Go board28 2 (R 25 l (one (2*m+2) r))
        (R 25 (one 2 l) (one (2*m) r)) := rfl
    have t := first.plus (ih (one 2 l))
    unfold one at t
    rw [rep_add] at t
    exact t.time (by omega)

lemma start (p q : ℕ) :
    Go board28 4 (pairTape 21 (p+3) q [] [])
      (R 25 (one 3 [false,false]) (one p (false::one (q+1) [false]))) := rfl

lemma scan_odd (m q : ℕ) :
    Go board28 (2*m+4) (pairTape 21 (2*m+3) q [] [])
      (R 25 (one (2*m+3) [false,false]) (false::one (q+1) [false])) := by
  have t := (start (2*m) q).plus (alternate m (one 3 [false,false]) (false::one (q+1) [false]))
  unfold one at t
  rw [rep_add] at t
  exact t.time (by omega)

lemma scan_even (m q : ℕ) :
    Go board28 (2*m+5) (pairTape 21 (2*m+4) q [] [])
      (R 26 (one (2*m+4) [false,false]) (false::one (q+1) [false])) := by
  have a := start (2*m+1) q
  let T := false::one (q+1) [false]
  have b := alternate m (one 3 [false,false]) (true::T)
  unfold one at b
  rw [rep_push true (2*m),rep_add] at b
  have c : Go board28 1 (R 25 (one (2*m+3) [false,false]) (true::T))
      (R 26 (one (2*m+4) [false,false]) T) := rfl
  exact ((a.plus b).plus c).time (by omega)

lemma return_slow (p q : ℕ) :
    Go board28 (p+3) (R 25 (one p [false,false]) (false::one (q+1) [false]))
      (pairTape 14 p q [] []) := by
  let T := false::one (q+1) [false]
  have f : Go board28 1 (R 25 (one p [false,false]) T)
      (L 27 (one p [false,false]) T) := rfl
  have g := Go.sweepL (show act board28 27 true=some (true,false,27) from rfl)
    p [false,false] T
  have r : Go board28 2 (L 27 [false,false] (one p T)) (pairTape 14 p q [] []) := rfl
  exact ((f.plus g).plus r).time (by omega)

lemma return_fast (p q : ℕ) :
    Go board28 (p+4) (R 26 (one (p+1) [false,false]) (false::one (q+1) [false]))
      (pairTape 21 p (q+1) [] []) := by
  let T := false::true::one (q+1) [false]
  have f : Go board28 2 (R 26 (one (p+1) [false,false]) (false::one (q+1) [false]))
      (L 9 (one p [false,false]) T) := rfl
  have g := Go.sweepL (show act board28 9 true=some (true,false,9) from rfl)
    p [false,false] T
  have r : Go board28 2 (L 9 [false,false] (one p T)) (pairTape 21 p (q+1) [] []) := rfl
  exact ((f.plus g).plus r).time (by omega)

theorem fast (p q : ℕ) (large : 4 ≤ p) (even : p%2=0) :
    run board28 (pair 21 p q) (2*p+4) = some (pair 21 (p-1) (q+1)) := by
  obtain ⟨m,rfl⟩ : ∃ m, p=2*m+4 := ⟨p/2-2,by omega⟩
  have t := (scan_even m q).plus (return_fast (2*m+3) q)
  have r := iterate_sound (t.time (show _=2*(2*m+4)+4 by omega))
  rw [view_pairTape allZero_nil allZero_nil,view_pairTape allZero_nil allZero_nil] at r
  exact r

theorem fallback (p q : ℕ) (hp : 1 ≤ p) (h : ¬(4 ≤ p ∧ p%2=0)) :
    run board28 (pair 21 p q) (2*p+4) = some (pair 14 p q) := by
  have g : Go board28 (2*p+4) (pairTape 21 p q [] []) (pairTape 14 p q [] []) := by
    by_cases lo : p < 3
    · interval_cases p <;> rfl
    obtain ⟨m,rfl⟩ : ∃ m, p=2*m+3 := ⟨p/2-1,by omega⟩
    exact ((scan_odd m q).plus (return_slow (2*m+3) q)).time (by omega)
  have r := iterate_sound g
  rwa [view_pairTape allZero_nil allZero_nil,view_pairTape allZero_nil allZero_nil] at r

end Goldbach18.Seed57.Fast
#print axioms Goldbach18.Seed57.Fast.fast
#print axioms Goldbach18.Seed57.Fast.fallback

