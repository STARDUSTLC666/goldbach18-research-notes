import FocusMonitor
import WeightedPower
import AllNear
import TimeSix
/-! Arithmetic consequences after the machine-only reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option exponentiation.threshold 26000
namespace New18
open Frontier Room.Orbit31 Gold32 Motion
variable {n u : ℕ}

def qSpan (n : ℕ) : ℕ := if n%3=0 then 2*195000 else 2*390000
def spanLimit (n u : ℕ) : Prop :=
  n^(8*(qSpan n+1)) < 2^4039*(2^4039*u^39)^(qSpan n)

lemma spread_bound (ev : n%2=0) (l : Last n u) : spanLimit n u := by
  unfold spanLimit qSpan
  split
  · next h => exact upper_spread_three ev l h
  exact upper_spread ev l

theorem restrict_spread (t : ℕ) :
    Oentry (run fullStep fullBlank t) ↔ ∃ k u, FirstBad (2*k+4) ∧
      Gold30.Constraints (2*k+4) u ∧ (2*k+4)^8 < 2^4000*u^39 ∧
      (2*k+4)^16 < 2^1152*u^79 ∧ spanLimit (2*k+4) u ∧
      (Gold29.stock (2*k+4) (u-1)).card ≤ 1+lanes (2*k+4)*width (2*k+4) u ∧
      t=Tick.schedule (k+1) ∧ run fullStep fullBlank t=fullPair 1 (2*k+3) := by
  rw [restrict_trigger]
  constructor
  · rintro ⟨k,v,b,c,y,z,e,h⟩
    exact ⟨k,v,b,c,y,z,spread_bound b.1 c.1,last_plain b.1 c.1,e,h⟩
  rintro ⟨k,v,b,c,y,z,_,_,e,h⟩
  exact ⟨k,v,b,c,y,z,e,h⟩

theorem gb_by_six (r : ℕ → ℕ) (big : ∀ N, ∃ j, N≤r j) :
    GB ↔ ∀ j, ∃ i ≤ Room.Time32.bound (2*r j+1),
      ¬inside (r j) (Room.drift fullBlank i) :=
  full_equivalence.symm.trans (Room.Time32.sparse_six r big)
end New18
#print axioms New18.spread_bound
#print axioms New18.restrict_spread
#print axioms New18.gb_by_six
