import OrbitBlock
import OrbitExamples
/-! A sharp bound on the first B0 retry, with unrestricted read-head
motion, runtime and final tape except for a short right-hand prefix.
This is a local obstruction for Orbit, not a state lower bound. -/
set_option autoImplicit false
namespace TM17.OrbitCheck

def Meets (a b : ℕ) :=
  ∃ m : Machine 17, LocalEdit m ∧
    (∃ s, First m a s (view left9)) ∧ ∃ t, First m b t (view right9)

theorem obstruction {a b : ℕ} (l : 5≤a) (r : 7≤b) : ¬ Meets a b := by
  rintro ⟨m,e,⟨s,f⟩,⟨t,g⟩⟩
  exact noThree e ⟨⟨s, firstLegal (weaken f l)⟩,⟨t, firstLegal (weaken g r)⟩⟩

theorem sharpRight (b : ℕ) : Meets 5 b ↔ b≤6 := by
  constructor
  · intro h
    by_contra! bad
    exact obstruction (by decide) bad h
  · intro h
    obtain ⟨e,f,g⟩ := atSix
    exact ⟨six,e,⟨88,weaken f (by decide)⟩,⟨573,weaken g h⟩⟩

theorem sharpLeft (a : ℕ) : Meets a 11 ↔ a≤4 := by
  constructor
  · intro h
    by_contra! bad
    exact obstruction bad (by decide) h
  · intro h
    obtain ⟨e,f,g⟩ := atTwelve
    exact ⟨twelve,e,⟨28,weaken f h⟩,⟨193,weaken g (by decide)⟩⟩

theorem noStandard : ¬ Meets 5 11 := obstruction (by decide) (by decide)
end TM17.OrbitCheck
#print axioms TM17.OrbitCheck.sharpRight
#print axioms TM17.OrbitCheck.sharpLeft
#print axioms TM17.OrbitCheck.noStandard
