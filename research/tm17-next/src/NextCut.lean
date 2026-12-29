import NextBlank
/-! Deleting any subset of the 34 actions without changing any surviving
action cannot give a late halt on the blank tape, for any start state.
The exact extremum is three successful steps. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Next.Blank
variable {M : Machine 17} {s : Fin 17} {t j n : ℕ} {x y : Config 17}

def Trim (M : Machine 17) : Prop :=
  ∀ q b, act M q b=none ∨ act M q b=act machine q b

def Stops (M : Machine 17) (s : Fin 17) (t : ℕ) : Prop :=
  ∃ c, run M (blank s) t=some c ∧ step M c=none

theorem dead : step M x=none ↔ act M x.1 (x.2 0)=none := by
  unfold step act
  exact Option.map_eq_none_iff

theorem lift (trim : Trim M) (h : step M x=some y) : step machine x=some y := by
  rcases trim x.1 (x.2 0) with e|e
  · rw [dead.mpr e] at h
    contradiction
  unfold act at e
  simp only [step] at h ⊢
  rw [e] at h
  exact h

theorem sameRun (trim : Trim M) (h : run M x t=some y) : run machine x t=some y := by
  induction t generalizing y with
  | zero => exact h
  | succ t ih =>
    change (run M x t).bind (step M)=some y at h
    obtain ⟨z,g,u⟩ := Option.bind_eq_some_iff.mp h
    rw [run_add,ih g]
    exact lift trim u

theorem live (trim : Trim M) (h : run M (blank s) t=some x)
    (seen : run machine (blank s) j=some y) (lt : j<t) :
    act M y.1 (y.2 0)≠none := by
  rw [show t=j+(1+(t-j-1)) by omega,run_add] at h
  obtain ⟨z,g,u⟩ := Option.bind_eq_some_iff.mp h
  have e := sameRun trim g
  rw [seen] at e
  obtain rfl := Option.some.inj e
  rw [run_add] at u
  change (step M y).bind _=some x at u
  intro f
  rw [dead.mpr f] at u
  contradiction

theorem stopBound (trim : Trim M) (halt : Stops M s t) : t≤3 := by
  obtain ⟨x,h,f⟩ := halt
  obtain ⟨j,hj,y,seen,e,r⟩ := sampled s t (sameRun trim h)
  by_contra! gt
  have ok := live trim h seen (by omega)
  rw [e,r] at ok
  exact ok (dead.mp f)

def sharp : Machine 17 := fun q =>
  if q=11 then (none,(machine q).2) else machine q

theorem attainable : Trim sharp ∧ Stops sharp 2 3 := by
  have g : Go sharp 3 (vacant 2) (tail 2 0) := rfl
  refine ⟨by unfold Trim;decide +kernel,view (tail 2 0),?_,?_⟩
  · rw [←view_vacant]
    exact iterate_sound g
  exact (show step sharp (view (tail 2 0))=none from rfl)

/-- The number-theoretic predicate and the two requirements for
    a fixed table and initial state, as in the public task. -/
def Bad (n : ℕ) := 4≤n ∧ Even n ∧
  ∀ p q : ℕ, p.Prime → q.Prime → p+q≠n

def Timed (M : Machine 17) (s : Fin 17) : Prop :=
  ∀ t, Stops M s t → ∃ n, Bad n ∧ n≤2*t+4

def Spec (M : Machine 17) (s : Fin 17) : Prop :=
  ((∃ t, Stops M s t) ↔ ∃ n, Bad n) ∧ Timed M s

theorem aboveTen (bad : Bad n) : 10<n := by
  obtain ⟨lo,⟨k,h⟩,none⟩ := bad
  by_contra! small
  have h4 := none 2 2 (by decide) (by decide)
  have h6 := none 3 3 (by decide) (by decide)
  have h8 := none 3 5 (by decide) (by decide)
  have h10 := none 3 7 (by decide) (by decide)
  omega

theorem timedIff (trim : Trim M) : Timed M s ↔ ¬∃ t, Stops M s t := by
  constructor
  · rintro timed ⟨t,h⟩
    obtain ⟨n,bad,le⟩ := timed t h
    have := stopBound trim h
    have := aboveTen bad
    omega
  intro no t h
  exact (no ⟨t,h⟩).elim

theorem specIff (trim : Trim M) :
    Spec M s ↔ (¬∃ t, Stops M s t) ∧ (¬∃ n, Bad n) := by
  unfold Spec
  rw [timedIff trim]
  exact ⟨fun h => ⟨h.2,fun bad => h.2 (h.1.mpr bad)⟩,
    fun h => ⟨iff_of_false h.1 h.2,h.1⟩⟩

end TM17.Next.Blank
#print axioms TM17.Next.Blank.stopBound
#print axioms TM17.Next.Blank.attainable
#print axioms TM17.Next.Blank.timedIff
#print axioms TM17.Next.Blank.specIff
