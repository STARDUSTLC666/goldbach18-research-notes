import BoundaryCount
import RelayZero
/-! Transfer to the state-0 numbering. A finite tape is represented by
a zipper or by a total tape and an interval containing its support and 0. -/
set_option autoImplicit false
namespace TM17.Relay.Boundary

variable {N t : ℕ} {c : Config 17}

theorem changeTwice (x : Config 17) : changeState (changeState x)=x := by
  apply Prod.ext
  · exact involution _
  · rfl

theorem insideChange (h : Inside N c) : Inside N (changeState c) := h

theorem zeroTime (c : Config 17) (t : ℕ) :
    HaltAt0 c t ↔ HaltAt (changeState c) t := by
  have exactTime := haltAt0Iff (changeState c) t
  rw [changeTwice] at exactTime
  exact exactTime

theorem haltBound0 (h : Inside N c) (stop : HaltAt0 c t) : t<bound N :=
  haltBound (insideChange h) ((zeroTime _ _).mp stop)

theorem boundedIff0 (h : Inside N c) :
    (∃ t, HaltAt0 c t) ↔ run machine0 c (bound N)=none := by
  have path := run0 (changeState c) (bound N)
  rw [changeTwice] at path
  rw [exists_congr (zeroTime c),path]
  change Halts (changeState c) ↔ _
  rw [boundedIff (insideChange h)]
  cases run machine (changeState c) (bound N) <;> simp

def decideHalt0 (a : Tape 17) : Bool :=
  (run machine0 (view a) (bound (a.left.length+a.right.length))).isNone

theorem decideHalt0Iff (a : Tape 17) :
    decideHalt0 a=true ↔ ∃ t, HaltAt0 (view a) t := by
  rw [boundedIff0 (viewInside a)]
  unfold decideHalt0
  cases run machine0 (view a) (bound (a.left.length+a.right.length)) <;> simp

def decidableTape0 (a : Tape 17) : Decidable (∃ t, HaltAt0 (view a) t) :=
  decidable_of_iff _ (decideHalt0Iff a)

/-- Supplied absolute endpoints L, R measured from the initial head. -/
theorem endpoints {L R : ℤ} (lo : L≤0) (hi : 0≤R)
    (outside : ∀ i, i<L ∨ R<i → c.2 i=false) : Inside (R-L).toNat c := by
  refine ⟨R,hi,by omega,?_⟩
  intro i out
  exact outside i (by omega)

theorem byRadius (h : ∀ i, i< -(N:ℤ) ∨ (N:ℤ)<i → c.2 i=false) (stop : HaltAt c t) :
    t<17*(2*N+2)*2^(2*N+1) := by
  have box : Inside (2*N) c := by
    have a := endpoints (c:=c) (L:= -(N:ℤ)) (R:=(N:ℤ)) (by omega) (by omega) h
    rw [show ((N:ℤ) - -(N:ℤ)).toNat = 2*N by omega] at a
    exact a
  exact haltBound box stop

end TM17.Relay.Boundary
#print axioms TM17.Relay.Boundary.haltBound0
#print axioms TM17.Relay.Boundary.boundedIff0
#print axioms TM17.Relay.Boundary.decidableTape0
#print axioms TM17.Relay.Boundary.endpoints
#print axioms TM17.Relay.Boundary.byRadius
