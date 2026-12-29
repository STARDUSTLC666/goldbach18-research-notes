import RelayResult
/-! External control. The single-step intervention redirects A0 to D
at time 10. Times count completed moves. A second variant changes D0
for the first eleven moves, then restores it. Neither switch occurs
autonomously in a machine in this file. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace TM17.Pulse

def redirect (s : Fin 17) : Machine 17 := fun q =>
  if q=s then (some (true,true,3),(Relay.table q).2) else Relay.table q

theorem onlySlot (s q : Fin 17) (b : Bool) :
    act (redirect s) q b = if q=s ∧ b=false then some (true,true,3) else act Relay.table q b := by
  by_cases same : q=s <;> cases b <;> simp [act, redirect, same]

theorem changes :
    act Relay.table 0 false = some (true,true,0) ∧
    act (redirect 0) 0 false = some (true,true,3) ∧
    act Relay.table 3 false = some (false,true,16) ∧
    act (redirect 3) 3 false = some (true,true,3) := by decide

def pad (s : Fin 17) := R s [false,false] (zero 15 [])
theorem padView (s : Fin 17) : view (pad s) = blank s := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero 2 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 14 allZero_nil j

def afterTen := R (k:=17) 0 (one 10 [false,false]) (zero 5 [])
def joined := R (k:=17) 3 (one 11 [false,false]) (zero 4 [])

theorem original : run Relay.table Relay.seed 11 = some (view joined) := by
  change run Relay.table (Relay.twin 9) 11 = _
  rw [←Relay.twinView]
  exact iterate_sound (show Go Relay.table 11 (Relay.twinTape 9 [] []) joined from rfl)

theorem single :
    (run Relay.table (blank 0) 10).bind (step (redirect 0)) =
      run Relay.table Relay.seed 11 := by
  rw [←padView,iterate_sound (show Go Relay.table 10 (pad 0) afterTen from rfl),original]
  exact iterate_sound (show Go (redirect 0) 1 afterTen joined from rfl)

theorem eleven :
    run (redirect 3) (blank 3) 11 = run Relay.table Relay.seed 11 := by
  rw [←padView,original]
  exact iterate_sound (show Go (redirect 3) 11 (pad 3) joined from rfl)

def trajectory (t : ℕ) : Option (Config 17) :=
  if t≤10 then run Relay.table (blank 0) t else
    ((run Relay.table (blank 0) 10).bind (step (redirect 0))).bind
      (fun x => run Relay.table x (t-11))

theorem first {t : ℕ} (h : t≤10) : trajectory t = run Relay.table (blank 0) t :=
  ite_eq_left h

theorem later {t : ℕ} (h : 10<t) : trajectory t = run Relay.table Relay.seed t := by
  unfold trajectory
  rw [ite_eq_right (by omega),single,←run_add,show 11+(t-11)=t by omega]

theorem also (t : ℕ) :
    (run (redirect 3) (blank 3) 11).bind (fun x => run Relay.table x t) =
      trajectory (11+t) := by
  rw [eleven,←run_add,later (by omega)]

theorem launch :
    trajectory 15 = some (view (Relay.pair 9 1 [] [])) ∧
    trajectory 399 = some (view (Relay.pair 7 3 [] [])) := by
  rw [later (t:=15) (by decide),later (t:=399) (by decide)]
  refine ⟨?_,Relay.boot⟩
  change run Relay.table (Relay.twin 9) 15 = _
  rw [←Relay.twinView]
  exact iterate_sound (Relay.enterOne 9 [] [])

def leftRun (t : ℕ) := R (k:=17) 0 (one t []) []
theorem scan (t : ℕ) :
    run Relay.table (blank 0) t = some (view (leftRun t)) := by
  have r := Go.sweepR (show act Relay.table 0 false=some (true,true,0) from rfl)
    t [] [false]
  rw [rep_push] at r
  have v : view (R (k:=17) 0 [] (zero (t+1) []))=blank 0 := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => rfl
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero t allZero_nil j
  rw [←v]
  exact iterate_sound r

theorem different {i t : ℕ} (lt : i<t) :
    run Relay.table (blank 0) i ≠ run Relay.table (blank 0) t := by
  rw [scan,scan]
  intro e
  have b := congrArg (fun c : Config 17 => c.2 (.negSucc i)) (Option.some.inj e)
  change (one i [])[i]?.getD false = (one t [])[i]?.getD false at b
  have u : (one t [])[i]?.getD false = true := (read_rep _ _ _ _).mpr (.inl ⟨lt,rfl⟩)
  rw [←b] at u
  rcases (read_rep _ _ _ _).mp u with l|l
  · exact (lt_irrefl _ l.1)
  have q := l.2
  contradiction

end TM17.Pulse
#print axioms TM17.Pulse.single
#print axioms TM17.Pulse.eleven
#print axioms TM17.Pulse.also
#print axioms TM17.Pulse.launch
#print axioms TM17.Pulse.different
