import TurnLock
/-! State normalization adapted from PhaseGoal (R87).
Only labels A and C are exchanged, including transition targets. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Turn

def flip (i : Fin 17) := if i=0 then (2:Fin 17) else if i=2 then 0 else i
theorem inverse : ∀ i, flip (flip i)=i := by decide +kernel

def target (a : Move 17) : Move 17 := (a.1,a.2.1,flip a.2.2)
def rename (x : Config 17) : Config 17 := (flip x.1,x.2)
def swap (m : Machine 17) : Machine 17 := fun i =>
  ((m (flip i)).1.map target,(m (flip i)).2.map target)

theorem swapStep (m : Machine 17) (x : Config 17) :
    step (swap m) (rename x)=(step m x).map rename := by
  unfold step swap rename
  simp only [inverse]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (m x.1).1 <;> rfl
  · simp only [ite_true]
    cases (m x.1).2 <;> rfl

theorem swapRun (m : Machine 17) (x : Config 17) (t : ℕ) :
    run (swap m) (rename x) t=(run m x t).map rename := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add m,ih]
    cases run m x t with
    | none => rfl
    | some z => exact swapStep m z

theorem selfInverse (m : Machine 17) : swap (swap m)=m := by
  have e (a : Option (Move 17)) : (a.map target).map target=a := by
    cases a <;> simp [target,inverse]
  funext i
  simp only [swap,inverse,e]

def normalized := swap table

theorem same (t : ℕ) :
    run normalized (blank 0) t=(run table (blank 2) t).map rename :=
  swapRun table (blank 2) t

theorem bootZero :
    run normalized (blank 0) 54=some (rename (view (point 3 3 [] []))) := by
  rw [same,boot];rfl

theorem atZero :
    run normalized (blank 0) 11101838=some (rename (view (point 89 9 [] []))) := by
  rw [same,fromBlank];rfl

theorem driftZero (i : ℕ) :
    run normalized (blank 0) (11509430+i)=some (rename (view (drift 89 i []))) := by
  rw [same,drifting];rfl

theorem zeroNever (x : Config 17) : step normalized x≠none := by
  have e : rename (rename x)=x := by simp [rename,inverse]
  rw [←e,normalized,swapStep]
  exact fun h => never _ (Option.map_eq_none_iff.mp h)

theorem zeroForced (m : Machine 17)
    (h : ∀ t, t≤176 → run normalized (blank 0) t=run m (blank 0) t) :
    normalized=m := by
  have eq : table=swap m := by
    apply forced
    intro t bound
    have w := congrArg (Option.map rename) (h t bound)
    rw [←swapRun,←swapRun,normalized,selfInverse] at w
    exact w
  exact (congrArg swap eq).trans (selfInverse m)

end TM17.Turn
#print axioms TM17.Turn.same
#print axioms TM17.Turn.bootZero
#print axioms TM17.Turn.atZero
#print axioms TM17.Turn.driftZero
#print axioms TM17.Turn.zeroNever
#print axioms TM17.Turn.zeroForced
