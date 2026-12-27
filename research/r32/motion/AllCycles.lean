import BoundFinal
import ClosedAway
import RoomPigeon
/- Complete classification of physical cycles, for every initial
state on every two-sided binary tape, with no bound on the width. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace New18.Room.Orbit31
open Motion
variable {x : FullConf} {p : ℕ}

theorem cycles (x : FullConf) (p : ℕ) (hp : 0<p) (h : Closed x p) : Locked x := by
  by_contra no
  obtain ⟨l,r,e⟩ := cut_cycle hp h no
  exact no_list_O l r hp e

theorem all_periods (hp : 0<p) (h : Closed x p) (n : ℕ) : Closed x n ↔ n%2=0 :=
  (cycles x p hp h).periods n

def localPair (x : FullConf) :=
  (x.1=.M ∧ x.2 0=true ∧ x.2 1=false) ∨ (x.1=.F ∧ x.2 0=false ∧ x.2 (-1)=true)

theorem local_iff (x : FullConf) : Locked x ↔ localPair x := by
  rw [locked_iff,←hit_iff]
  have u (s : State) (a b : Bool) : hit s a b=true ↔
      (s=.M ∧ a=true ∧ b=false) ∨ (s=.F ∧ a=false ∧ b=true) := by
    cases s <;> cases a <;> cases b <;> decide +kernel
  rw [u,localPair]
  constructor <;> rintro (⟨e,y,z⟩|⟨e,y,z⟩)
  · exact .inl ⟨e,y,by simpa [fullStep,e,y,action] using z⟩
  · exact .inr ⟨e,y,by simpa [fullStep,e,y,action] using z⟩
  · exact .inl ⟨e,y,by simpa [fullStep,e,y,action] using z⟩
  · exact .inr ⟨e,y,by simpa [fullStep,e,y,action] using z⟩

theorem classification (hp : 0<p) :
    Closed x p ↔ p%2=0 ∧ localPair x :=
  ⟨fun h => ⟨(all_periods hp h p).mp h,(local_iff _).mp (cycles x p hp h)⟩,
   fun h => (((local_iff _).mpr h.2).periods p).mpr h.1⟩

theorem finite_room (x : FullConf) (i j : ℕ) :
    ¬Stay x i j (18*(i+j+1)*2^(i+j+1)) := room_limit cycles x i j

theorem bounded_iff_pair (x : FullConf) :
    (∃ r : ℕ, ∀ t, inside r (drift x t)) ↔ ∃ t, localPair (run fullStep x t) := by
  rw [bounded_iff]
  constructor
  · rintro ⟨t,p,l,h⟩
    exact ⟨t,((classification l).mp h).2⟩
  rintro ⟨t,h⟩
  exact ⟨t,2,by decide,(classification (by decide : 0<2)).mpr ⟨rfl,h⟩⟩

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.cycles
#print axioms New18.Room.Orbit31.all_periods
#print axioms New18.Room.Orbit31.classification
#print axioms New18.Room.Orbit31.finite_room
#print axioms New18.Room.Orbit31.bounded_iff_pair
