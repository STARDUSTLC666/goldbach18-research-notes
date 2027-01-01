import EJSharp
/-! Exactly three cells of left context suffice for the halting time. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

theorem rewind3 (l r : Bits) : rewind (l.take 3) r=rewind l r := by
  match l with
  | true::true::true::t =>
    unfold rewind
    change delay _ (bead (pad true (0+3) r)) = delay _ (bead (pad true (leftRun t+3) r))
    rw [longBead,longBead]
    rfl
  | [] | false::_ | [true] | true::false::_ | [true,true] | true::true::false::_ => rfl

theorem rewind2 (l r : Bits) : rewind (l.take 2) (true::r)=rewind l (true::r) := by
  match l with
  | true::true::t =>
    unfold rewind
    rw [pad_append,pad_append]
    change delay _ (bead (pad true (0+3) r)) = delay _ (bead (pad true (leftRun t+3) r))
    rw [longBead,longBead]
    rfl
  | [] | false::_ | [true] | true::false::_ => rfl

theorem rewind1 (l r : Bits) :
    rewind (l.take 1) (true::true::r)=rewind l (true::true::r) := by
  match l with
  | true::t =>
    unfold rewind
    rw [pad_append,pad_append,pad_append,pad_append]
    change delay _ (bead (pad true (0+3) r)) = delay _ (bead (pad true (leftRun t+3) r))
    rw [longBead,longBead]
    rfl
  | [] | false::_ => rfl

theorem qLocal (l r : Bits) : readQ (l.take 3) r=readQ l r := by
  unfold readQ
  split
  · cases l <;> rfl
  · exact rewind3 _ _

theorem pLocal (l r : Bits) : fromP (l.take 3) r=fromP l r := by
  cases l with
  | nil => rfl
  | cons b l =>
    unfold fromP
    split
    · rfl
    · cases b
      · exact congrArg (delay 1) (rewind2 l r.tail)
      · cases l <;> rfl

theorem dLocal (l r : Bits) : fromD (l.take 3) r=fromD l r := by
  unfold fromD
  split
  · match l with
    | false::false::t =>
      exact congrArg (delay 1) (congrArg (delay 1) (rewind1 t r.tail))
    | false::true::t => cases t <;> rfl
    | [] | [_] | true::_::_ => rfl
  · rfl

theorem push {f : Bits → Option ℕ} (h : ∀ l : Bits, f (l.take 3)=f l) (l : Bits) :
    f (false::l.take 3)=f (false::l) := by
  rw [← h (false::l.take 3),← h (false::l)]
  simp [List.take_take]

theorem kLocal (l r : Bits) : fromK (l.take 3) r=fromK l r := by
  unfold fromK
  split
  · exact congrArg (delay 1) (push (f:=fun l => fromD l r.tail) (fun m => dLocal m _) _)
  · rfl

theorem aLocal (l r : Bits) : fromA (l.take 3) r=fromA l r := by
  unfold fromA
  split
  · rfl
  · exact congrArg (delay 1) (push (f:=fun l => fromK l r.tail) (fun m => kLocal m _) _)

theorem local3 (s : S) (l r : Bits) :
    predict (l.take 3) r s=predict l r s := by
  cases s <;> try rfl
  · exact aLocal _ _
  · exact dLocal _ _
  · simp only [predict]
    unfold fromE
    split
    · exact congrArg (delay 1) (push (f:=fun l => fromP l r.tail) (fun m => pLocal m _) _)
    · rfl
  · exact kLocal _ _
  · exact pLocal _ _
  · exact qLocal _ _

theorem cutoff (s : S) (l r : Bits) (t : ℕ) :
    Stops step (view ⟨s,l.take 3,r⟩) t ↔ Stops step (view ⟨s,l,r⟩) t := by
  rw [halting,halting,local3]

theorem exactLeft (k : ℕ) :
    (∀ s l r t, Stops step (view ⟨s,l.take k,r⟩) t ↔ Stops step (view ⟨s,l,r⟩) t)
      ↔ 3 ≤ k := by
  constructor
  · intro works
    by_contra small
    have eq := works Q [true,true,true] [] 13
    have other := works Q [true,true] [] 13
    have h : [true,true,true].take k = [true,true].take k := by
      have : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl
    rw [h,other,halting,halting] at eq
    change (delay 9 (bead [true,true])=some 13) ↔
      (delay 12 (bead [true,true,true])=some 13) at eq
    rw [bead,bead] at eq
    exact (show (none : Option ℕ) ≠ some 13 by decide) (eq.mp rfl)
  · intro le s l r t
    rw [←cutoff s (l.take k) r t,List.take_take,min_eq_left le,cutoff]

end TM103.Stack
#print axioms TM103.Stack.exactLeft
