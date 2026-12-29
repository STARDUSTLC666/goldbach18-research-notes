import Monitor
/-! First occurrence of the two-cell test, with an exact time shift,
decoding of the least counterexample and a lower bound on the time. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Local16
open Bound16
open ZeroStart (Stops)
open ZeroStart.Glory (certified)
open RowClock (trace f Least)

abbrev Ends := Stops f ZeroStart.Glory.blank
def First (t : ℕ) := Event t ∧ ∀ k, k<t → ¬Event k

theorem seen {t : ℕ} (s : Ends (t+1)) : Event t := by
  obtain ⟨y,g,h⟩ := s
  change (trace t).bind f = some y at g
  obtain ⟨x,e,d⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨_,projects e,(signalIff d).mpr h⟩

theorem before {t : ℕ} (g : Event t) : ∃ j, j≤t ∧ Ends (j+1) := by
  have pref : ∀ i, (∃ x, trace i=some x) ∨ (∃ k, k < i ∧ Ends k) := by
    intro i
    induction i with
    | zero => exact Or.inl ⟨_,rfl⟩
    | succ i ih =>
      rcases ih with ⟨x,h⟩|⟨k,a,b⟩
      · cases e : f x with
        | none => exact Or.inr ⟨i,by omega,x,h,e⟩
        | some y =>
          left
          refine ⟨y,?_⟩
          change (trace i).bind f=some y
          rw [h,Option.bind_some,e]
      · exact Or.inr ⟨k,by omega,b⟩
  rcases pref (t+1) with ⟨y,e⟩|⟨k,a,b⟩
  · have z := e
    change (trace t).bind f=some y at e
    obtain ⟨x,r,h⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨u,hu,s⟩ := g
    have eq := Option.some.inj (hu.symm.trans (projects r))
    exact ⟨t,le_rfl,y,z,(signalIff h).mp (eq ▸ s)⟩
  · cases k with
    | zero =>
      obtain ⟨y,h,stop⟩ := b
      change some ZeroStart.Glory.blank = some y at h
      cases h
      exact absurd stop (by decide +kernel)
    | succ j => exact ⟨j,by omega,b⟩

theorem exactShift {t : ℕ} : First t ↔ Ends (t+1) := by
  constructor
  · rintro ⟨g,a⟩
    obtain ⟨j,h,b⟩ := before g
    rcases h.eq_or_lt with eq|lt
    · exact eq ▸ b
    · exact (a j lt (seen b)).elim
  · intro s
    refine ⟨seen s,?_⟩
    intro i hi g
    obtain ⟨j,h,b⟩ := before g
    have := RowClock.stopTime s b
    omega

def display (n : ℕ) : Config 16 :=
  (2,fun j : ℤ => decide (2≤j ∧ j<(n:ℤ)))

theorem readOutput {t : ℕ} (s : First t) :
    ∃ n, Least n ∧ path16 (t+1)=some (display n) ∧ n^2+668 ≤ 4*t := by
  obtain ⟨x,e,h⟩ := exactShift.mp s
  obtain ⟨n,b,rfl,w⟩ := RowClock.decode e h
  exact ⟨n,b,projects e,by omega⟩

theorem time {t : ℕ} (s : Event t) :
    ∃ n, Least n ∧ n^2+668 ≤ 4*t ∧ n≤2*t+4 := by
  obtain ⟨j,le,z⟩ := before s
  obtain ⟨n,b,_,w⟩ := readOutput (exactShift.mpr z)
  have a := b.1.1
  refine ⟨n,b,by omega,?_⟩
  nlinarith

theorem localGoal :
    ((∃ t, Event t) ↔ ∃ n, Bad n) ∧
    (∀ t, Event t → ∃ n, Bad n ∧ n≤2*t+4) := by
  constructor
  · constructor
    · rintro ⟨t,z⟩
      obtain ⟨n,b,_⟩ := time z
      exact ⟨n,b.1⟩
    intro bad
    obtain ⟨t,h⟩ := certified.1.mpr bad
    cases t with
    | zero =>
      obtain ⟨x,e,z⟩ := h
      change some ZeroStart.Glory.blank=some x at e
      cases e
      exact absurd z (by decide +kernel)
    | succ t => exact ⟨t,seen h⟩
  intro t e
  obtain ⟨n,b,_,a⟩ := time e
  exact ⟨n,b.1,a⟩

theorem noSignalIff :
    (∀ t, ¬ Event t) ↔ ∀ n : ℕ, 4≤n → Even n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  rw [← not_exists,localGoal.1]
  constructor
  · intro h n l ev
    by_contra! b
    exact h ⟨n,l,ev,b⟩
  rintro g ⟨n,l,e,b⟩
  obtain ⟨p,q,a,c,f⟩ := g n l e
  exact b p q a c f

end TM17.Local16
#print axioms TM17.Local16.original
#print axioms TM17.Local16.localGoal
#print axioms TM17.Local16.noSignalIff
#print axioms TM17.Local16.exactShift
#print axioms TM17.Local16.readOutput
