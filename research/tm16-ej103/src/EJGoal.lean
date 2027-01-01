import EJTape
/-! Consequences for the two obligations of the blank-tape task.
The auxiliary prefix cost b is zero for the original question. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

def GoalAt (b : ℕ) (x : Frame) : Prop :=
  ((∃ t, Stops step x t) ↔ ∃ n, BadEven n) ∧
  ∀ t, Stops step x t → ∃ n, BadEven n ∧ n≤2*(b+t)+4

def Goldbach : Prop := ∀ n, ¬BadEven n

theorem neverIff {x : Frame} (b : ℕ) (h : ∀ t, ¬Stops step x t) :
    GoalAt b x ↔ Goldbach := by
  constructor
  · intro good n e
    obtain ⟨t,st⟩ := good.1.mpr ⟨n,e⟩
    exact h t st
  · intro all
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨t,st⟩;exact (h t st).elim
    · rintro ⟨n,e⟩;exact (all n e).elim
    · intro t st;exact (h t st).elim

theorem seedIff (b : ℕ) {T : ℤ → Bool} (h : FiniteTape T) :
    GoalAt b (0,T) ↔ Goldbach := neverIff b (noSeed h).2.1

/-- A loader, if any, used b steps before entering the unmodified table.
Any checked range reaching the stated cutoff excludes all early halts. -/
theorem loadedIff (s : Fin 16) (b : ℕ) {T : ℤ → Bool} {L R : ℕ} (h : Bounds T L R)
    (checked : ∀ n, n≤2*(b+max 13 (5*R))+4 → ¬BadEven n) :
    GoalAt b (s,T) ↔ Goldbach ∧ integerPredict s T R=none := by
  have non (st : GoalAt b (s,T)) (t : ℕ) : ¬ Stops step (s,T) t := by
    intro e
    obtain ⟨n,bad,le⟩ := st.2 t e
    have := integerCutoff s h t e
    exact checked n (by omega) bad
  constructor
  · intro st
    refine ⟨(neverIff b (non st)).mp st,?_⟩
    cases eq : integerPredict s T R with
    | none => rfl
    | some t => exact (non st t ((integerExact s h t).mpr eq)).elim
  · rintro ⟨all,eq⟩
    refine (neverIff b ?_).mpr all
    intro t e
    rw [integerExact s h,eq] at e
    contradiction

theorem blankPrediction (s : S) :
    predict [] [] s = if s=O then some 0 else none := by
  cases s <;> simp [predict,fromA,fromI,fromE,fromP,fromK,fromD,
    readQ,rewind,atO,front,leftRun,pad,bead,delay]

theorem blankView (s : S) :
    (number s,fun _ : ℤ => false) = view ⟨s,[],[]⟩ := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> rfl

/-- All choices of start state, with no prewritten bits. -/
theorem blankAll (s : S) :
    GoalAt 0 (number s,fun _ => false) ↔ s≠O ∧ Goldbach := by
  rw [blankView]
  by_cases x : s=O
  · subst s
    constructor
    · intro good
      have st : Stops step (view ⟨O,[],[]⟩) 0 := (halting _ _ _ _).mpr rfl
      obtain ⟨n,⟨lo,_,bad⟩,le⟩ := good.2 0 st
      exact (bad 2 2 (by decide) (by decide) (by omega)).elim
    · exact fun h => (h.1 rfl).elim
  · have live : ∀ t, ¬Stops step (view ⟨s,[],[]⟩) t :=
      (foreverIff _ _ _).mpr (by rw [blankPrediction,ite_eq_right x])
    exact ⟨fun h => ⟨x,(neverIff 0 live).mp h⟩,fun h => (neverIff 0 live).mpr h.2⟩

end TM103.Stack
#print axioms TM103.Stack.seedIff
#print axioms TM103.Stack.loadedIff
#print axioms TM103.Stack.blankAll
