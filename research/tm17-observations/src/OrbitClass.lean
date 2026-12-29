import OrbitUnique
import OrbitCensus
/-! Classification with no assumed correspondence between source and
target control states. Even the six disconnected action words suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace TM17.Next.Orbit
open Touch History
variable {k : ℕ} {M : Machine k} {a : Config k} {offset : ℕ}

def Records (M : Machine k) := ∃ q, Atlas M q chart

theorem classify (h : Records M) (le : k≤17) : k=17 ∧ Shape M := by
  obtain ⟨q,t⟩ := h
  obtain ⟨f,g⟩ := recover t (wiring t le)
  obtain ⟨x,y,e⟩ := actual g le
  refine ⟨le_antisymm le (minimum g),f ∘ basis,x,y,names g le,?_⟩
  intro j b
  change act M (f (basis j)) b=_
  rw [History.row g,action,Option.map_some]
  change some ((out (j,b)).1,(out (j,b)).2,f (j,b))=
    some ((out (j,b)).1,(out (j,b)).2,((f ∘ basis) ∘ redirect x y) (j,b))
  exact congrArg (fun s => some ((out (j,b)).1,(out (j,b)).2,s)) (congrFun e _)

theorem lower (h : Records M) : 17≤k := by
  by_cases le : k≤17
  · exact le_of_eq (classify h le).1.symm
  exact le_of_not_ge le

theorem normal (h : Tracks M a offset) (le : k≤17) : k=17 ∧ Shape M :=
  classify (observations h) le

theorem exactForm (le : k≤17) :
    ((∃ a d, Tracks M a d) ↔ Shape M) ∧ (Records M ↔ Shape M) := by
  have g : Shape M → ∃ a d, Tracks M a d := by
    rintro ⟨_,_,_,r⟩
    exact ⟨_,_,r.tracks⟩
  refine ⟨⟨?_,g⟩,⟨fun h => (classify h le).2,?_⟩⟩
  · rintro ⟨_,_,h⟩
    exact (normal h le).2
  intro h
  obtain ⟨_,_,r⟩ := g h
  exact observations r

theorem noHalt (h : Records M) (le : k≤17) : ∀ z, step M z≠none := by
  obtain ⟨_,_,_,a⟩ := (classify h le).2
  exact a.total

theorem noBlank (s : Fin k) (le : k≤17) : ¬Tracks M (blank s) offset := by
  intro h
  obtain ⟨_,_,_,a⟩ := (normal h le).2
  exact a.noBlank s offset h

theorem optimal (x y : Bool) : Records (variant x y) ∧ Tracks (variant x y) initial 0 :=
  ⟨observations (attained x y),attained x y⟩
end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.classify
#print axioms TM17.Next.Orbit.lower
#print axioms TM17.Next.Orbit.normal
#print axioms TM17.Next.Orbit.exactForm
#print axioms TM17.Next.Orbit.noHalt
#print axioms TM17.Next.Orbit.noBlank
#print axioms TM17.Next.Orbit.optimal
