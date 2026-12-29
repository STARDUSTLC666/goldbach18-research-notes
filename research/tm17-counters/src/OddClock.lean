import Tape68
/-! A common schedule for diagonal enumeration of ordered positive odd pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.OddClock
variable {k : ℕ}
structure Cost where
  start : ℕ
  inner : ℕ → ℕ → ℕ
  next : ℕ → ℕ

def within (c : Cost) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => within c m i + c.inner (m-i-1) i

def row (c : Cost) : ℕ → ℕ
  | 0 => c.start
  | m+1 => row c m + within c m m + c.next m

def atPair (c : Cost) (a b : ℕ) := row c (a+b) + within c (a+b) b

structure Schedule (M : Machine k) (s : Fin k) (c : Cost) (d : ℕ → ℕ → Config k) : Prop where
  boot : run M (blank s) c.start=some (d 1 1)
  inner : ∀ a b, run M (d (2*a+3) (2*b+1)) (c.inner a b)=some (d (2*a+1) (2*b+3))
  next : ∀ b, run M (d 1 (2*b+1)) (c.next b)=some (d (2*b+3) 1)

variable {M : Machine k} {s : Fin k} {c : Cost} {d : ℕ → ℕ → Config k}
theorem visit (w : Schedule M s c d) (a b : ℕ) :
    run M (blank s) (atPair c a b)=some (d (2*a+1) (2*b+1)) := by
  have move (m : ℕ) (base : run M (blank s) (row c m)=some (d (2*m+1) 1))
      (i : ℕ) (le : i≤m) :
      run M (blank s) (row c m+within c m i)=some (d (2*(m-i)+1) (2*i+1)) := by
    induction i with
    | zero => simpa only [within, Nat.add_zero, Nat.sub_zero] using base
    | succ i ih =>
      rw [within, ←Nat.add_assoc,run_add,ih (by omega)]
      rw [show 2*(m-i)+1=2*(m-i-1)+3 by omega]
      exact (w.inner (m-i-1) i).trans (by rw [show 2*(m-i-1)+1=2*(m-(i+1))+1 by omega,
        show 2*i+3=2*(i+1)+1 by omega])
  have base (m : ℕ) : run M (blank s) (row c m)=some (d (2*m+1) 1) := by
    induction m with
    | zero => exact w.boot
    | succ m ih =>
      rw [row,run_add,move m ih m le_rfl, Nat.sub_self]
      exact (w.next m).trans (by rw [show 2*m+3=2*(m+1)+1 by omega])
  simpa only [Nat.add_sub_cancel, atPair] using move (a+b) (base (a+b)) b (by omega)

theorem rightPad (a b : ℕ) (l : Bits) (s : Fin k) (v : Bool) :
    view (⟨s,l,v,false::one a (zero b [])⟩ : Tape k) =
    view (⟨s,l,v,false::one a []⟩ : Tape k) := by
  have tail (j : ℕ) : (zero b [])[j]?.getD false=false := by
    induction b generalizing j with
    | zero => cases j <;> rfl
    | succ u ih => cases j with
      | zero => rfl
      | succ j => exact ih j
  have same (j : ℕ) : (one a (zero b []))[j]?.getD false=(one a [])[j]?.getD false := by
    induction a generalizing j with
    | zero => simpa only [one,rep_zero,List.getElem?_nil, Option.getD_none] using tail j
    | succ u ih => cases j with
      | zero => rfl
      | succ j => exact ih j
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j => exact same j

end TM17.OddClock
#print axioms TM17.OddClock.visit
