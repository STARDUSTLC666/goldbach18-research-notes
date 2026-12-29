import CounterWide
/-! Local wiring lemmas. The states are arbitrary labels. These lemmas
do not assume that an entire trial routine and the required rules fit
into any particular state budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.CounterWiring
variable {k : ℕ} {M : Machine k} {p j o t q i u : Fin k}
variable (a : act M p false = some (true,false,j))
include a

/-- Three steps move a separator left by two and hand control to t,
with the head on the cell immediately to the left of the new gap. -/
theorem transfer (b : act M j true = some (true,false,o))
    (c : act M o true = some (false,false,t)) (l r : Bits) :
    Go M 3 (L p (false::true::true::l) r) (L t l (false::true::true::r)) :=
  ((Go.stepL a (true::true::l) r).plus
    (Go.stepL b (true::l) (true::r))).plus
    (Go.stepL c l (true::true::r))

/-- The same first step can share a launch on the two leading zeros.
The third action restores the leading zero that was temporarily set. -/
theorem launch (b : act M j false = some (false,true,q))
    (c : act M q true = some (false,true,i))
    (d : act M i true = some (true,true,u)) (l r : Bits) :
    Go M 4 (L p (false::false::l) (true::r)) (R u (true::false::false::l) r) :=
  (((Go.stepL a (false::l) (true::r)).plus
    (Go.stepR b l (true::true::r))).plus
    (Go.stepR c (false::l) (true::r))).plus
    (Go.stepR d (false::false::l) r)

/-- An alternative two-step entrance can test the remaining left length. -/
theorem inspect (b : act M j true = some (false,false,o)) (l r : Bits) :
    Go M 2 (L p (false::true::l) r) (L o l (false::true::r)) :=
  (Go.stepL a (true::l) r).plus (Go.stepL b l (true::r))

theorem stop (b : act M j true = some (false,false,o))
    (c : act M o false = none) (l r : Bits) :
    run M (view (L p (false::true::false::l) r)) 3=none := by
  rw [show 3=2+1 by rfl,run_add, iterate_sound (inspect a b (false::l) r)]
  change (act M o false).map _=none
  rw [c];rfl

end TM17.CounterWiring
#print axioms TM17.CounterWiring.transfer
#print axioms TM17.CounterWiring.launch
#print axioms TM17.CounterWiring.inspect
#print axioms TM17.CounterWiring.stop
