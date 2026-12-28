import CounterRule66
/-! Exact powers-of-two orbit of the two counters. The overflow lemma
holds for arbitrary digits beyond the carry and arbitrary shielded data. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 15000
namespace Goldbach18.Counter66
open Cross49 Patch60 Masks61 Change62

def stack (d : Bool) (n : ℕ) (digitsLeft r : Bits) :=
  frame d n (digitsLeft.headD false) digitsLeft.tail r

def rewind (d : Bool) (n : ℕ) := 1+dist d (n+1)+(if d then 3 else 2)
def cost (d : Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost d n + rewind d n + cost d n + (if d then 4 else 3)

lemma stretch (d : Bool) (n : ℕ) (l : Bits) :
    rep false (dist d n) (true::digits d l)=
      (rep false n (true::l)).headD false ::digits d (rep false n (true::l)).tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases d <;> cases n <;> simp only [dist,rep, Bool.false_eq_true,ite_false, ite_true] at ih ⊢
    all_goals first | rfl | rw [ih]; rfl

theorem resetExact (d : Bool) (n : ℕ) (l r : Bits) :
    Go (core d) (rewind d n) (frame d n false l r)
      (stack d 0 (rep false n (true::l)) r) := by
  have a : Go (core d) 1 (frame d n false l r)
      (R 12 (true::digits d l) (rep false (dist d (n+1)) (true::r))) := rfl
  have f := Go.sweepR (show act (core d) 12 false=some (false,true,12) from rfl)
    (dist d (n+1)) (true::digits d l) (true::r)
  have t : Go (core d) (if d then 3 else 2)
      (R 12 (rep false (dist d (n+1)) (true::digits d l)) (true::r))
      (L 6 (rep false (dist d n) (true::digits d l)) (rep false (dist d 1) (true::r))) := by
    cases d <;> rfl
  rw [stretch d n l] at t
  exact (a.plus f).plus t

/-- Starting with n zero low digits, the machine reaches the next
higher bit with all n low digits cleared. -/
theorem overflow (d : Bool) (n : ℕ) (l r : Bits) :
    Go (core d) (cost d n) (stack d 0 (rep false n l) r) (stack d n l r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have a := ih (false::l)
    rw [rep_push] at a
    exact ((a.plus (resetExact d n l r)).plus (ih (true::l))).plus (carry d n l r)

lemma duration (d : Bool) (n : ℕ) :
    cost d n + (if d then 4 else 3) + rewind d (n+1) =
      (if d then 12 else 8) * 2^n := by
  induction n with
  | zero => cases d <;> rfl
  | succ n ih =>
    rw [cost,pow_succ]
    simp only [rewind,dist] at ih ⊢
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ih ⊢ <;> omega

def mark (d : Bool) (n : ℕ) (r : Bits) :=
  stack d 0 (rep false n [true]) r

theorem double (d : Bool) (n : ℕ) (r : Bits) :
    Go (core d) ((if d then 12 else 8) * 2^n)
      (mark d n r) (mark d (n+1) r) := by
  exact (((overflow d n [true] r).plus (carry d n [] r)).plus
    (resetExact d (n+1) [] r)).time (duration d n)

def time (d : Bool) (m : ℕ) :=
  if d then 12 * 2^m + 13 else 128 * 2^m - 105

lemma nextTime (d : Bool) (m : ℕ) : time d (m+1) =
    time d m + (if d then 12 else 8) * 2^(cleared d + m) := by
  have h : 0 < 2^m := by positivity
  cases d <;> simp only [time,cleared,Bool.false_eq_true,ite_false,ite_true,pow_succ,pow_add]
    <;> norm_num <;> omega

theorem powers (d : Bool) (m : ℕ) :
    run (core d) (pair 14 3 2) (time d m) =
      some (view (mark d (cleared d + m) (suffix d))) := by
  induction m with
  | zero =>
    rw [show time d 0=start d + rewind d (cleared d) by cases d <;> rfl,run_add,entrance]
    exact iterate_sound (resetExact d (cleared d) [] (suffix d))
  | succ m ih =>
    rw [nextTime,run_add,ih]
    exact iterate_sound (double d (cleared d + m) (suffix d))

end Goldbach18.Counter66
#print axioms Goldbach18.Counter66.stretch
#print axioms Goldbach18.Counter66.resetExact
#print axioms Goldbach18.Counter66.overflow
#print axioms Goldbach18.Counter66.duration
#print axioms Goldbach18.Counter66.double
#print axioms Goldbach18.Counter66.nextTime
#print axioms Goldbach18.Counter66.powers
