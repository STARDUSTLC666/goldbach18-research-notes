import FlowColumn56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

/-- Time from the diagonal entrance to the first F0 on its outer rim.
The entrance at the same column of row r carries 2(r-i) extra cells. -/
def dwell (i : ℕ) := fork i i - Flow54.start i
def length (r i : ℕ) := dwell i + 2*(r-i)

theorem Cell.at_tip (v : Cell r i) : Decode49.Attempt r (tip i) (other r (tip i)) := by
  have h := top i
  have u := h.low
  have y := h.high
  have z := v.low
  refine ⟨v.prior,fun p q a b l d e => h.max p a (v.high p q a b l d e) d,?_,u,?_,h.clear⟩ <;>
    unfold other <;> omega

theorem Cell.extend (v : Cell r i) :
    later r i+length r i=Span47.startAt (atRow r (tip i)) (tip i) (other r (tip i)) := by
  have u := (top i).high
  have w := translated v.low
  have z := v.low
  have e : Flow54.start i ≤ fork i i := by unfold Flow54.start fork atRow;omega
  have l : later r i+dwell i=fork r i := by unfold dwell;omega
  rw [length,←Nat.add_assoc,l]
  unfold Span47.startAt fork other
  omega

theorem Cell.endpoints (v : Cell r i) :
    visit (later r i+length r i)=(.F,false) ∧
    pos (later r i+length r i)=rim r ∧ later r i+length r i<Flow54.start (r+1) := by
  have y := v.at_tip.slot
  rw [v.extend]
  refine ⟨y.entry.stamp,y.entry.head.trans (off r),?_⟩
  obtain ⟨g,m,e,h,l,_⟩ := v.at_tip
  have a := (Flow44.arrived g m h l e).time
  rw [Flow40.advance h] at a
  have u := Decode49.length h l y.free
  unfold Span47.startAt Flow54.start
  omega

lemma ahead (t n : ℕ) : pos (t+n) ≤ pos t+n := by
  induction n with
  | zero => simp
  | succ n ih => rw [←Nat.add_assoc,Blink46.move];split <;> omega

theorem diagonal_first (g : Good (i+1)) (l : 0 < i) :
    First i (dwell i) ∧ drag i<dwell i ∧ 4*(i+1)^3 < 3*dwell i := by
  obtain ⟨n,e⟩ := first g
  have y := (locate l g e).1
  rw [show dwell i=n by unfold dwell;omega]
  exact ⟨e,e.length g.prev l⟩

theorem Cell.first (v : Cell r i) (g : Good (i+1)) (u : t<length r i) :
    pos (later r i+t) < rim r := by
  have a := v.low
  obtain ⟨f,_⟩ := diagonal_first g v.positive
  rcases a.eq_or_lt with e|e
  · subst r
    rw [show later i i=Flow54.start i by simp [later,atRow,Flow54.start]]
    exact f.earlier _ (by unfold length at u;omega)
  have m := replay g.prev e f v.real
  by_cases h : t<dwell i
  · rw [←Mark33.blank_drift,(m.frames t h.le).head,Mark33.blank_drift]
    have := f.earlier t h
    unfold rim at *
    unfold Flow54.offset
    omega
  have y := ahead (later r i+dwell i) (t-dwell i)
  rw [show later r i+dwell i+(t-dwell i)=later r i+t by omega,
    ←Mark33.blank_drift (i:=later r i+dwell i),(m.frames _ le_rfl).head,Mark33.blank_drift,
    f.head] at y
  unfold length at u
  unfold rim Flow54.offset at *
  omega

end New18.Room.Flow56
#print axioms New18.Room.Flow56.Cell.at_tip
#print axioms New18.Room.Flow56.Cell.extend
#print axioms New18.Room.Flow56.Cell.endpoints
#print axioms New18.Room.Flow56.diagonal_first
#print axioms New18.Room.Flow56.Cell.first
