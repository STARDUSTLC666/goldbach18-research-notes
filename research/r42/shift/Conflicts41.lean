import Tail41
/-! Forced paths between small inputs. A different final bit on a terminal tape
rules out any intermediate detour through the required destination. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} {start z : Fin k} (s : Shift M)
variable (spec : Spec M start s.qO z)
include spec

private theorem evenPath : reaches M (pair s.qO 2 2) (pair s.qO 5 3) := by
  refine ((spec.rules 2 2 le_rfl le_rfl).1 (by decide)).trans ?_
  refine ((spec.rules 4 2 (by decide) le_rfl).2 (by decide)).trans ?_
  refine ((spec.rules 3 3 (by decide) (by decide)).1 (by decide)).trans ?_
  exact (spec.rules 6 2 (by decide) le_rfl).2 (by decide)

private theorem oddPath : reaches M (pair s.qO 3 2) (pair s.qO 5 2) :=
  (spec.rules 3 2 (by decide) le_rfl).1 (by decide)

private theorem oddLong : reaches M (pair s.qO 3 2) (pair s.qO 7 2) :=
  (s.oddPath spec).trans ((spec.rules 5 2 (by decide) le_rfl).1 (by decide))

theorem noGap {r : Bits} (hc : act M s.qC false = none)
    (kick : s.Kick 0 (false::r)) : False := by
  have first := ((s.afterKick kick 0 0 (by decide)).trans
    (s.repair 2 (true::false::r) (by decide))).trans (s.tailStop 1 r (by decide))
  have last := ((s.afterKick kick 3 1 (by decide)).trans
    (s.repair 6 (true::false::r) (by decide))).trans (s.tailStop 5 r (by decide))
  have h := same_halt first ((s.evenPath spec).trans last) (s.terminal hc) (s.terminal hc)
  have e := congrArg (fun c : Config k => c.2 (-8)) h
  have clash : false = true := e
  contradiction

theorem noShort {r : Bits} (hc : act M s.qC false = none)
    (kick : s.Kick 0 (true::false::r)) : False := by
  have first := (s.afterKick kick 1 0 (by decide)).trans (s.tailStop 3 r (by decide))
  have last := (s.afterKick kick 3 0 (by decide)).trans (s.tailStop 5 r (by decide))
  have h := same_halt first ((s.oddPath spec).trans last) (s.terminal hc) (s.terminal hc)
  have e := congrArg (fun c : Config k => c.2 (-10)) h
  have clash : false = true := e
  contradiction

theorem noTwo {r : Bits} (hc : act M s.qC false = none)
    (kick : s.Kick 2 (true::false::r)) : False := by
  have first := (s.afterKick kick 1 0 (by decide)).trans (s.tailStop 5 r (by decide))
  have last := (s.afterKick kick 5 0 (by decide)).trans (s.tailStop 9 r (by decide))
  have h := same_halt first ((s.oddLong spec).trans last) (s.terminal hc) (s.terminal hc)
  have e := congrArg (fun c : Config k => c.2 (-12)) h
  have clash : false = true := e
  contradiction

theorem noThree {r : Bits} (hc : act M s.qC false = none)
    (kick : s.Kick 3 (true::false::r)) : False := by
  have first := (s.afterKick kick 0 0 (by decide)).trans (s.tailStop 5 r (by decide))
  have last := (s.afterKick kick 3 1 (by decide)).trans (s.tailStop 9 r (by decide))
  have h := same_halt first ((s.evenPath spec).trans last) (s.terminal hc) (s.terminal hc)
  have e := congrArg (fun c : Config k => c.2 (-12)) h
  have clash : false = true := e
  contradiction

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.noGap
#print axioms Goldbach18.Mirror41.Shift.noShort
#print axioms Goldbach18.Mirror41.Shift.noTwo
#print axioms Goldbach18.Mirror41.Shift.noThree
