import Counter3
/-! Three states with a free C0 action. The blank run enumerates
every pair of nonnegative integers, including the axes. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Counter3

def padded (p q n : ℕ) : Tape 3 := ⟨0,one p [false],false,one q (zero n [])⟩
theorem view_padded (p q n : ℕ) : view (padded p q n)=view (point p q) := by
  have tail (i : ℕ) : (zero n [])[i]?.getD false=false := by
    induction n generalizing i with
    | zero => cases i <;> rfl
    | succ n ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  have same (i : ℕ) : (one q (zero n []))[i]?.getD false=(one q [])[i]?.getD false := by
    induction q generalizing i with
    | zero => simpa only [one,rep_zero,List.getElem?_nil,Option.getD_none] using tail i
    | succ q ih => cases i with
      | zero => rfl
      | succ i => exact ih i
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ j => exact same j

end TM17.Counter3

namespace TM17.CounterSpare
open Counter3 (point padded view_padded)
abbrev Hole := Option (Move 3)

def table (z : Hole) : Machine 3
  | 0 => (some (true,false,1),some (true,true,0))
  | 1 => (some (false,true,0),some (false,true,2))
  | _ => (z,some (true,false,0))

variable (z : Hole)

theorem empty : view (point 0 0) = blank 0 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j =>
    change [false][j]?.getD false=false
    cases j <;> simp
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change ([] : Bits)[j]?.getD false=false
      simp

theorem shift (p q : ℕ) :
    Go (table z) 3 (point (p+1) q) (point p (q+1)) := rfl

theorem many (p q m : ℕ) :
    Go (table z) (3*m) (point (p+m) q) (point p (q+m)) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [show q+(m+1)=q+1+m by omega]
    exact ((shift z (p+m) q).plus (ih (q+1))).time (by omega)

theorem grow (q : ℕ) :
    Go (table z) (q+3) (padded 0 q 1) (point (q+1) 0) := by
  have p : Go (table z) 2 (padded 0 q 1) (R 0 [false] (one (q+1) [false])) := rfl
  have right := Go.sweepR (show act (table z) 0 true=some (true,true,0) from rfl)
    (q+1) [false] [false]
  exact (p.plus right).time (by omega)

theorem next (q : ℕ) :
    run (table z) (view (point 0 q)) (q+3)=some (view (point (q+1) 0)) := by
  rw [←view_padded 0 q 1]
  exact iterate_sound (grow z q)

def row : ℕ → ℕ
  | 0 => 0
  | n+1 => row n + 3*n + (n+3)

def time (p q : ℕ) := row (p+q)+3*q

theorem startRow (n : ℕ) :
    run (table z) (blank 0) (row n)=some (view (point n 0)) := by
  induction n with
  | zero => rw [empty];rfl
  | succ n ih =>
    have path := many z 0 0 n
    rw [Nat.zero_add] at path
    rw [row,run_add,run_add,ih,Option.bind_some,iterate_sound path]
    exact next z n

theorem visit (p q : ℕ) :
    run (table z) (blank 0) (time p q)=some (view (point p q)) := by
  have path := many z p 0 q
  rw [Nat.zero_add] at path
  rw [time,run_add,startRow]
  exact iterate_sound path

theorem forever (t : ℕ) : run (table z) (blank 0) t ≠ none := by
  have hits := visit z 0 t
  have later : t ≤ time 0 t := by unfold time;omega
  rw [←Nat.add_sub_of_le later,run_add] at hits
  intro h
  rw [h] at hits
  contradiction

theorem same (t : ℕ) :
    run (table z) (blank 0) t = run (table none) (blank 0) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have pos := forever none (t+1)
    change (run (table none) (blank 0) t).bind (step (table none)) ≠ none at pos
    change (run (table z) (blank 0) t).bind (step (table z)) =
      (run (table none) (blank 0) t).bind (step (table none))
    rw [ih]
    cases h : run (table none) (blank 0) t with
    | none => rfl
    | some x =>
      rw [h] at pos
      suffices band : act (table z) x.1 (x.2 0) = act (table none) x.1 (x.2 0) by
        change (act _ _ _).map _=(act _ _ _).map _
        rw [band]
      have active : act (table none) x.1 (x.2 0) ≠ none := by
        intro e
        change (act (table none) x.1 (x.2 0)).map _ ≠ none at pos
        rw [e] at pos
        contradiction
      generalize x.1 = s at active ⊢
      generalize x.2 0 = b at active ⊢
      obtain h : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases h with rfl|rfl|rfl <;> cases b <;> first | rfl | exact (active rfl).elim

end TM17.CounterSpare
#print axioms TM17.CounterSpare.visit
#print axioms TM17.CounterSpare.forever
#print axioms TM17.CounterSpare.same
