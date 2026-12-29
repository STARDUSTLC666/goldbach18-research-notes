import NextCycle
import NextOne
/-! The single mark at −27 covers rows from 26 onward.
Each earlier even row has an elementary explicit witness.
State 0 is obtained by interchanging A with O. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Next

theorem below26 (n : ℕ) (big : 4≤n) (ev : Even n) (low : n<26) : Has n := by
  obtain ⟨k,e⟩ := ev
  by_cases h4 : n=4
  · exact ⟨2,2,by decide,by decide,by omega⟩
  by_cases h6 : n=6
  · exact ⟨3,3,by decide,by decide,by omega⟩
  by_cases h8 : n=8
  · exact ⟨3,5,by decide,by decide,by omega⟩
  by_cases h10 : n=10
  · exact ⟨3,7,by decide,by decide,by omega⟩
  by_cases h12 : n=12
  · exact ⟨5,7,by decide,by decide,by omega⟩
  by_cases h14 : n=14
  · exact ⟨3,11,by decide,by decide,by omega⟩
  by_cases h16 : n=16
  · exact ⟨3,13,by decide,by decide,by omega⟩
  by_cases h18 : n=18
  · exact ⟨5,13,by decide,by decide,by omega⟩
  by_cases h20 : n=20
  · exact ⟨3,17,by decide,by decide,by omega⟩
  by_cases h22 : n=22
  · exact ⟨3,19,by decide,by decide,by omega⟩
  by_cases h24 : n=24
  · exact ⟨5,19,by decide,by decide,by omega⟩
  omega

def solo : Track where
  init := initial
  base := 26
  cost := 20622
  west := 27
  launch := boot
  large := by decide
  leftBlank := by intro i hi;simp [initial];omega
  rightBlank := by intro i hi;simp [initial]
  below := below26

theorem soloEquiv :
    (∀ n : ℕ, 4≤n → Even n → Has n) ↔
    ∀ a u, a<u → run machine initial a≠run machine initial u :=
  strongGoldbach solo

theorem least {a u : ℕ} (h : repeats initial a u) :
    ∃ n, Bad n ∧ (∀ m, Bad m → n≤m) ∧ n≤a ∧
      ∃ b, run machine initial a=some (phase n b) := by
  obtain ⟨i,b,f,bad,le,g⟩ := terminal (s:=solo) h
  exact ⟨_,bad,fun _ => minimal f,le,b,g⟩

def switch (q : Fin 17) : Fin 17 := if q=0 then 14 else if q=14 then 0 else q
def lift (x : Config 17) : Config 17 := (switch x.1,x.2)
def change (a : Move 17) : Move 17 := (a.1,a.2.1,switch a.2.2)
def machine0 : Machine 17 := fun s =>
  ((machine (switch s)).1.map change,(machine (switch s)).2.map change)

theorem twice : ∀ s : Fin 17, switch (switch s)=s := by decide

theorem liftStep (x : Config 17) :
    step machine0 (lift x)=(step machine x).map lift := by
  unfold step machine0 lift
  simp only [twice]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (machine x.1).1 <;> rfl
  · simp only [ite_true]
    cases (machine x.1).2 <;> rfl

theorem liftRun (x : Config 17) (t : ℕ) :
    run machine0 (lift x) t=(run machine x t).map lift := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add machine,ih]
    cases run machine x t with
    | none => rfl
    | some y => exact liftStep y

def initial0 : Config 17 := (0,fun i => decide (i= -27))

theorem sameTime (a u : ℕ) :
    run machine0 initial0 a=run machine0 initial0 u ↔
    run machine initial a=run machine initial u := by
  rw [show initial0=lift initial from rfl,liftRun,liftRun]
  refine ⟨fun h => ?_,fun h => congrArg (Option.map lift) h⟩
  have e := congrArg (Option.map lift) h
  have b : ∀ x : Option (Config 17), (x.map lift).map lift=x := by
    rintro (_|⟨s,y⟩)
    · rfl
    change some (switch (switch s),y)=_
    rw [twice]
  rwa [b,b] at e

theorem fixedStart :
    (∀ n : ℕ, 4≤n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ↔
    ∀ a u, a<u → run machine0 initial0 a≠run machine0 initial0 u := by
  simp only [ne_eq,sameTime]
  exact soloEquiv

theorem exactStart {a u : ℕ} (lt : a<u)
    (eq : run machine0 initial0 a=run machine0 initial0 u) :
    (∃ n, Bad n ∧ (∀ m, Bad m → n≤m) ∧ n≤a ∧
      ∃ b, run machine0 initial0 a=some (lift (phase n b))) ∧
    (∀ d, run machine0 initial0 a=run machine0 initial0 (a+d) ↔ 2∣d) := by
  have rep : repeats initial a u := ⟨lt,(sameTime _ _).mp eq⟩
  obtain ⟨n,bad,sm,le,b,g⟩ := least rep
  refine ⟨⟨n,bad,sm,le,b,?_⟩,fun d => (sameTime _ _).trans (exactPeriod (s:=solo) rep d)⟩
  rw [show initial0=lift initial from rfl,liftRun,g]
  rfl

theorem everyDefined : ∀ s b, act machine0 s b ≠ none := by decide +kernel

theorem genuineBlank (t : ℕ) :
    run machine0 (blank 0) t=some (lift (view (L 14 [] (one t [])))) := by
  rw [show (blank 0 : Config 17)=lift (blank 14) from rfl,liftRun,(blankRun t).1]
  rfl

end TM17.Next
#print axioms TM17.Next.soloEquiv
#print axioms TM17.Next.least
#print axioms TM17.Next.fixedStart
#print axioms TM17.Next.exactStart
#print axioms TM17.Next.everyDefined
#print axioms TM17.Next.genuineBlank
