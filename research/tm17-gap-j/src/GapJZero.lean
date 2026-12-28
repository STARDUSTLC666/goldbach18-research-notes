import GapJCycle
import Start17
/-! Official start index and exact logical scope of this example. -/
set_option autoImplicit false
namespace TM17.Gap.J

def zeroMachine := Label.number machine 9

theorem fromZero (t : ℕ) : run zeroMachine (blank 0) t =
    (run machine (blank 9) t).map (Label.enc 9) := Label.trace _ _ _

theorem clockZero (n : ℕ) :
    run zeroMachine (blank 0) (clock n)=some (entry 5 2 (pile n)) := by
  rw [fromZero,path]
  rfl

theorem zeroLive (t : ℕ) : ∃ c, run zeroMachine (blank 0) t=some c := by
  obtain ⟨x,h⟩ := present t
  exact ⟨Label.enc 9 x,by rw [fromZero,h];rfl⟩

theorem zeroDistinct (i j : ℕ) (lt : i<j) :
    run zeroMachine (blank 0) i≠run zeroMachine (blank 0) j := by
  obtain ⟨x,h⟩ := present i
  obtain ⟨y,g⟩ := present j
  intro e
  rw [fromZero,fromZero,h,g] at e
  have eq : Label.enc 9 x=Label.enc 9 y := Option.some.inj e
  have back := congrArg (Label.enc 9) eq
  rw [Label.unc,Label.unc] at back
  exact neverRepeats i j lt (by rw [h,g,back])

theorem exactScope : Rows.BlankSpec zeroMachine 0 ↔ Label.EveryEven :=
  Label.liveIff zeroLive

end TM17.Gap.J
#print axioms TM17.Gap.J.clockZero
#print axioms TM17.Gap.J.zeroLive
#print axioms TM17.Gap.J.zeroDistinct
#print axioms TM17.Gap.J.exactScope
