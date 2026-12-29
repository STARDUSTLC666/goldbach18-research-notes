import OrbitGap
/-! At the first bad right term the machine returns to the same
row if n-1 is composite and drifts forever otherwise. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace TM17.Orbit
variable {n p k : ℕ}

def loss (n : ℕ) := scan n + rightTime (A n) (C n)
def second (n : ℕ) := loss n + leftTime n
def cycleTime (n : ℕ) := second n + leftTime (n-1) + leftTime (n-2)
def escapeTime (n : ℕ) := second n + (leftCost (n-1)+3)
def drift (p i : ℕ) :=
  R (k:=17) 5 (zero i (true::true::false::back p [])) []

theorem evenBad (h : 4≤n) (e : 2∣n) : ¬n.Prime := by
  intro hp
  have := hp.eq_two_or_odd
  omega

theorem driftStart (h : p.Prime) :
    run table (input p 1) (leftCost p+3) = some (view (drift p 0)) := by
  have path := left h.two_le [] [true,true]
  rw [(test h.two_le [] []).1.zero.mpr h] at path
  have last : Go table 3 (gate p 0 [false] [true,true]) (drift p 0) := rfl
  exact iterate_sound (path.plus last)

theorem drifting (p i : ℕ) :
    run table (view (drift p 0)) i = some (view (drift p i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_add,ih]
    exact iterate_sound (show Go table 1 (drift p i) (drift p (i+1)) from rfl)

theorem infinite (p i : ℕ) :
    (view (drift p i)).1=5 ∧ (view (drift p i)).2 0=false ∧
    step table (view (drift p i)) = some (view (drift p (i+1))) :=
  ⟨rfl,rfl,iterate_sound (show Go table 1 (drift p i) (drift p (i+1)) from rfl)⟩

theorem afterBad (hn : 6≤n) (he : 2∣n) (bad : ¬Good n) :
    run table (row n) (second n) = some (input (n-1) 1) := by
  rw [second,run_add,loss,blocked hn bad]
  exact leftFail (by omega) (evenBad (by omega) he) 0

theorem cycle (hn : 6≤n) (he : 2∣n) (bad : ¬Good n) (no : ¬(n-1).Prime) :
    0<cycleTime n ∧ run table (row n) (cycleTime n)=some (row n) := by
  refine ⟨by unfold cycleTime leftTime;omega,?_⟩
  rw [cycleTime,run_add,run_add,afterBad hn he bad,Option.bind_some,
    leftFail (by omega) no,Option.bind_some]
  exact leftFail (by omega) (evenBad (by omega) (by omega)) 2

theorem escape (hn : 6≤n) (he : 2∣n) (bad : ¬Good n) (yes : (n-1).Prime) (i : ℕ) :
    run table (row n) (escapeTime n+i) = some (view (drift (n-1) i)) := by
  rw [escapeTime,run_add,run_add,afterBad hn he bad,Option.bind_some,driftStart yes]
  exact drifting _ _

theorem fate (hn : 6≤n) (he : 2∣n) :
    ∃ k, First n k ∧
      run table (row n) (time n k) = some (row (n+2*k)) ∧
      let m := n+2*k
      ((m-1).Prime ∧ ∀ i, run table (row m) (escapeTime m+i)=some (view (drift (m-1) i))) ∨
      (¬(m-1).Prime ∧ 0<cycleTime m ∧ run table (row m) (cycleTime m)=some (row m)) := by
  obtain ⟨k,f⟩ := firstExists he
  refine ⟨k,f,rows hn f.2,?_⟩
  by_cases a : (n+2*k-1).Prime
  · exact .inl ⟨a,escape (by omega) (by omega) f.1 a⟩
  exact .inr ⟨a,cycle (by omega) (by omega) f.1 a⟩

end TM17.Orbit
#print axioms TM17.Orbit.cycle
#print axioms TM17.Orbit.escape
#print axioms TM17.Orbit.fate
