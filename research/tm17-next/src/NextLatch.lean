import NextWatch
/-! A single pair of consecutive instruction reads marks the exact
first entrance into the exhaustion cycle. No stored tape or coordinate
is needed by this external observer. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Next.Touch

def lit (j : Fin 17) (a l r : Bool) : Bool :=
  decide ((j=12 ∧ a=false ∧ r=false) ∨ (j=1 ∧ a=false ∧ l=false))

def pulse (j : Fin 17) (a : Bool) (k : Fin 17) (b : Bool) : Bool :=
  decide (j=4 ∧ a=true ∧ k=12 ∧ b=false)

/-- Algebra of a single step on a local five-cell window. -/
def law (j : Fin 17) (a l r ll rr : Bool) (m : Option (Move 17)) : Bool :=
  match m with
  | none => false
  | some (w,d,k) =>
    let b := if d then r else l
    let y := if d then lit k b w rr else lit k b ll w
    let x := lit j a l r
    let v := pulse j a k b
    decide (y=(x || v) ∧ (v=true → x=false))

theorem chart : ∀ j a l r ll rr, law j a l r ll rr (act machine0 j a)=true := by
  decide +kernel

def fires (x y : Config 17) : Prop :=
  x.1=4 ∧ x.2 0=true ∧ y.1=12 ∧ y.2 0=false

theorem circuit {x y : Config 17} (h : step machine0 x=some y) :
    (flag y ↔ flag x ∨ fires x y) ∧ (fires x y → ¬flag x) := by
  let f := x.2
  have g := chart x.1 (f 0) (f (-1)) (f 1) (f (-2)) (f 2)
  change (act machine0 x.1 (f 0)).map _=some y at h
  obtain ⟨⟨w,d,k⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [e] at g
  have l : lit k (if d then f 1 else f (-1)) (if d then w else f (-2))
      (if d then f 2 else w)= (lit x.1 (f 0) (f (-1)) (f 1) ||
       pulse x.1 (f 0) k (if d then f 1 else f (-1))) ∧
      (pulse x.1 (f 0) k (if d then f 1 else f (-1))=true →
       lit x.1 (f 0) (f (-1)) (f 1)=false) := by
    cases d <;> exact of_decide_eq_true g
  have result :
      (lit k (if d then f 1 else f (-1)) (if d then w else f (-2))
        (if d then f 2 else w)=true ↔ lit x.1 (f 0) (f (-1)) (f 1)=true ∨
       pulse x.1 (f 0) k (if d then f 1 else f (-1))=true) ∧
      (pulse x.1 (f 0) k (if d then f 1 else f (-1))=true →
       ¬lit x.1 (f 0) (f (-1)) (f 1)=true) :=
    ⟨by rw [l.1,Bool.or_eq_true],fun b => by rw [l.2 b];decide⟩
  simp only [lit,pulse,decide_eq_true_eq] at result
  cases d <;> exact result

variable {t u : ℕ}

def PulseAt (t : ℕ) :=
  ∃ x y, run machine0 initial0 t=some x ∧ run machine0 initial0 (t+1)=some y ∧ fires x y

theorem live (t : ℕ) : ∃ x, run machine0 initial0 t=some x := by
  induction t with
  | zero => exact ⟨initial0,rfl⟩
  | succ t ih =>
    obtain ⟨x,h⟩ := ih
    rw [run_add,h,Option.bind_some]
    have g : step machine0 x≠none := fun e =>
      everyDefined _ _ (Option.map_eq_none_iff.mp e)
    cases f : step machine0 x with
    | none => exact (g f).elim
    | some y => exact ⟨y,f⟩

theorem lawAt (t : ℕ) :
    (SeenAt (t+1) ↔ SeenAt t ∨ PulseAt t) ∧ (PulseAt t → ¬SeenAt t) := by
  obtain ⟨x,h⟩ := live t
  obtain ⟨y,g⟩ := live (t+1)
  have e : step machine0 x=some y := by rw [run_add,h] at g;exact g
  have event : PulseAt t ↔ fires x y := by
    constructor
    · rintro ⟨z,w,a,b,q⟩
      obtain rfl := Option.some.inj (h.symm.trans a)
      obtain rfl := Option.some.inj (g.symm.trans b)
      exact q
    exact fun v => ⟨x,y,h,g,v⟩
  rw [event]
  simpa only [SeenAt,h,g,Option.some.injEq,exists_eq_left'] using circuit e

theorem stays (h : SeenAt t) (le : t≤u) : SeenAt u := by
  induction u,le using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact (lawAt j).1.mpr (.inl ih)

theorem firstSignal (t : ℕ) :
    PulseAt t ↔ SeenAt (t+1) ∧ ∀ i≤t, ¬SeenAt i := by
  constructor
  · intro h
    exact ⟨(lawAt t).1.mpr (.inr h),fun _ le hit => (lawAt t).2 h (stays hit le)⟩
  rintro ⟨hit,past⟩
  exact ((lawAt t).1.mp hit).resolve_left (past t le_rfl)

theorem uniqueSignal (h : PulseAt t) (g : PulseAt u) : t=u := by
  rcases lt_trichotomy t u with lt|eq|gt
  · exact ((lawAt u).2 g (stays ((firstSignal t).mp h).1 lt)).elim
  · exact eq
  exact ((lawAt t).2 h (stays ((firstSignal u).mp g).1 gt)).elim

theorem signalBound (h : PulseAt t) :
    ∃ n, Bad n ∧ (∀ m, Bad m → n≤m) ∧ n≤t+1 ∧
      ∃ b, run machine0 initial0 (t+1)=some (lift (phase n b)) :=
  timedSensor ((firstSignal t).mp h).1

theorem signalIff : (∃! t, PulseAt t) ↔ ∃ n, Bad n := by
  classical
  constructor
  · rintro ⟨t,h,_⟩
    obtain ⟨n,g,_⟩ := signalBound h
    exact ⟨n,g⟩
  intro bad
  obtain ⟨i,hit⟩ := rightComplete bad
  have seen : ∃ t, SeenAt t := ⟨i,rightSound hit⟩
  have early : ∀ m, m < Nat.find seen → ¬SeenAt m := fun _ => Nat.find_min seen
  have h := Nat.find_spec seen
  generalize Nat.find seen=k at early h
  cases k with
  | zero =>
    obtain ⟨x,e,f⟩ := h
    change some initial0=some x at e
    obtain rfl := Option.some.inj e
    exact absurd f (by decide)
  | succ t =>
    have p := (firstSignal t).mpr ⟨h,fun j le => early j (by omega)⟩
    exact ⟨t,p,fun _ g => uniqueSignal g p⟩

end TM17.Next.Touch
#print axioms TM17.Next.Touch.circuit
#print axioms TM17.Next.Touch.firstSignal
#print axioms TM17.Next.Touch.uniqueSignal
#print axioms TM17.Next.Touch.signalBound
#print axioms TM17.Next.Touch.signalIff
