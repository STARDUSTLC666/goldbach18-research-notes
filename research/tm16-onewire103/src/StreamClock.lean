import StreamCost
/-! Assemble an infinite partition of the real blank-tape run.
    The event time for a good row is just a harmless placeholder at its left end. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace QuickStream
open ZeroStart

def trace (t : Nat) : X := run start t
def rowN (k : Nat) := 8 + 2*k
def totals (d : Nat → Nat) : Nat → Nat
  | 0 => 175
  | k+1 => totals d k + d k

theorem bigRow (k : Nat) : 8≤rowN k := by unfold rowN; omega
theorem evenRow (k : Nat) : Even (rowN k) := ⟨k+4,by unfold rowN;omega⟩
theorem nextRow (k : Nat) : rowN (k+1)=rowN k+2 := by unfold rowN;omega

theorem indexBad {n : Nat} (b : BadEven n) : ∃ k, n=rowN k := by
  obtain ⟨lo,⟨m,eq⟩,no⟩ := b
  by_cases h : m<4
  · have : m=2 ∨ m=3 := by omega
    rcases this with rfl|rfl
    · exact False.elim (no 2 2 (by decide) (by decide) eq.symm)
    exact False.elim (no 3 3 (by decide) (by decide) eq.symm)
  exact ⟨m-4,by unfold rowN;omega⟩

structure Clock (T R : Nat → Nat) : Prop where
  initial : T 0=175
  cut : ∀ k, trace (T k)=line (rowN k)
  gap : ∀ k, T k+2*rowN k≤T (k+1)
  between : ∀ k, T k≤R k ∧ R k<T (k+1)
  signals : ∀ k t, T k≤t → t<T (k+1) →
    (alarm (trace t) ↔ BadEven (rowN k) ∧ t=R k)
  read : ∀ k, BadEven (rowN k) → trace (R k)=report (rowN k)
  cost : ∀ k, BadEven (rowN k) → T k+2*rowN k≤R k

theorem clock : ∃ T R, Clock T R := by
  choose d a H using fun k => windows (rowN k) (bigRow k) (evenRow k)
  let T := totals d
  let R := fun k => T k + a k
  have cut (k : Nat) : trace (T k)=line (rowN k) := by
    induction k with
    | zero => exact bootTime.1
    | succ k ih =>
      change run start (T k+d k)=_
      unfold trace at ih
      rw [runAdd,ih,(H k).reached,nextRow]
  have offset (k i : Nat) : trace (T k+i)=run (line (rowN k)) i := by
    have e := cut k
    unfold trace at *
    rw [runAdd,e]
  refine ⟨T,R,rfl,cut,?_,?_,?_,?_,?_⟩
  · intro k
    exact Nat.add_le_add_left (travelCost (bigRow k) (H k).reached) _
  · intro k
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (H k).interior _⟩
  · intro k t h g
    change t < T k+d k at g
    rw [show t=T k+(t-T k) by omega,offset,(H k).exactTime _ (by omega)]
    unfold R
    rw [Nat.add_right_inj]
  · intro k b
    unfold R
    rw [offset,(H k).readout b]
  · intro k b
    have e := ((H k).exactTime _ (H k).interior).mpr ⟨b,rfl⟩
    exact Nat.add_le_add_left (alertCost (bigRow k) e) _

section
variable {T R : Nat → Nat} (c : Clock T R)
include c

theorem Clock.increasing : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := c.between k
  omega

theorem Clock.ordered : StrictMono R := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_of_lt_of_le (c.between k).2 (c.between (k+1)).1

theorem Clock.bound (k : Nat) : 2*k^2+14*k+175≤T k := by
  induction k with
  | zero => rw [c.initial]; decide
  | succ k ih =>
    have e := c.gap k
    unfold rowN at e
    nlinarith

theorem Clock.time (k : Nat) (b : BadEven (rowN k)) :
    (rowN k+1)^2+301≤2*R k := by
  have e := c.cost k b
  have h := c.bound k
  unfold rowN at *
  nlinarith

theorem Clock.locate (t : Nat) (a : alarm (trace t)) :
    ∃ k, BadEven (rowN k) ∧ t=R k := by
  have lo : T 0 ≤ t := by
    rw [c.initial]
    by_contra! h
    exact bootTime.2 t h a
  have aux (j : Nat) (u : t<T (j+1)) : ∃ k, BadEven (rowN k) ∧ t=R k := by
    induction j with
    | zero => exact ⟨0,(c.signals 0 t lo u).mp a⟩
    | succ j ih =>
      by_cases w : t < T (j+1)
      · exact ih w
      exact ⟨_,(c.signals _ t (by omega : T (j+1)≤t) u).mp a⟩
  exact aux t (lt_of_lt_of_le (Nat.lt_succ_self _) (c.increasing.id_le _))

theorem Clock.enumerates (t : Nat) :
    alarm (trace t) ↔ ∃ k, BadEven (rowN k) ∧ t=R k := by
  refine ⟨c.locate t,?_⟩
  rintro ⟨k,b,rfl⟩
  rw [c.read k b]
  exact reportAlarm _

end
end QuickStream
#print axioms QuickStream.clock
#print axioms QuickStream.Clock.enumerates
#print axioms QuickStream.Clock.time
