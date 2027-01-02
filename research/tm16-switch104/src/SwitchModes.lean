import SwitchClock
/-! Select the stopping predicate before starting. The four 16-state
tables differ in at most two destinations. The 15-state table has no
absent instruction and has the same local readout. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM104.Switch
open ZeroStart S
variable {m : Mode} {n t : ℕ} {ok : Bool} {z : Zipper S}

def TwoCycle (m : Mode) (y : Frame m) :=
  iter (step m) y 2=some y ∧ step m y ≠ some y

theorem normal (h : Answer n ok z) (m : Mode) :
    if m.halt ok then step m (view m z)=none else TwoCycle m (view m z) := by
  obtain ⟨l,r,rfl⟩ := (shape h).2
  split
  next stop =>
    cases m with
    | small => contradiction
    | control a b =>
      cases ok <;> cases a <;> cases b <;> first | contradiction | rfl
  next loop =>
    have en : number m (response ok) = number m B := by
      apply Fin.ext
      change idCode m (response ok)=2
      cases ok <;> simp [response,idCode,loop]
    have e : view m ⟨response ok,false::l,false::r⟩=view m ⟨B,false::l,false::r⟩ :=
      Prod.ext en rfl
    rw [e]
    refine ⟨project m (freeze l r),?_⟩
    intro d
    have a : tick prog ⟨B,false::l,false::r⟩=some ⟨M,l,false::false::r⟩ := rfl
    have b := congrArg (fun x : Frame m => x.1.val)
      (Option.some.inj ((stepView m _ _ a).symm.trans d))
    exact absurd (show (12:ℕ)=2 from b) (by decide)

theorem result (h : Answer n ok z) (event : First m n t (view m z)) :
    (∀ u, Stops (step m) (input m n) u ↔ m.halt ok=true ∧ u=t) ∧
    (TwoCycle m (view m z) ↔ m.halt ok=false) := by
  have e := normal h m
  have g := event.1
  cases c : m.halt ok with
  | true =>
    rw [c] at e
    change step m (view m z)=none at e
    have d : Stops (step m) (input m n) t := ⟨_,g,e⟩
    constructor
    · intro u
      constructor
      · intro v
        exact ⟨rfl,Nat.le_antisymm (stop_split v.choose_spec.1 d).1 (stop_split g v).1⟩
      · rintro ⟨_,rfl⟩;exact d
    · constructor
      · exact fun loop => (noStop loop.1 0 ⟨_,rfl,e⟩).elim
      · intro bad;contradiction
  | false =>
    rw [c] at e
    change TwoCycle m (view m z) at e
    refine ⟨fun u => ⟨fun v => (noStop e.1 _ (stop_split g v).2).elim,?_⟩,iff_of_true e rfl⟩
    rintro ⟨bad,_⟩;contradiction

theorem switchIff (a b : Bool) (n : ℕ) (hn : 4≤n) :
    (∃ t, Stops (step (.control a b)) (input (.control a b) n) t) ↔
      (a=true ∧ HasPair n) ∨ (b=true ∧ ¬HasPair n) := by
  obtain ⟨ok,z,t,h,_,iff,all⟩ := synchronized n hn
  have r := (result h (all (.control a b)).1).1
  simp only [r,←iff]
  cases ok <;> simp [Mode.halt]

theorem positiveIff (n : ℕ) (hn : 4≤n) :
    (∃ t, Stops (step (.control true false)) (input (.control true false) n) t) ↔ HasPair n := by
  simp [switchIff _ _ n hn]

theorem negativeIff (n : ℕ) (hn : 4≤n) :
    (∃ t, Stops (step (.control false true)) (input (.control false true) n) t) ↔ ¬HasPair n := by
  simp [switchIff _ _ n hn]

theorem timeBound (m : Mode) (n t : ℕ) (hn : 4≤n)
    (hit : Stops (step m) (input m n) t) : n≤t+3 := by
  obtain ⟨_,_,_,a,le,_,all⟩ := synchronized n hn
  rwa [(((result a (all m).1).1 t).mp hit).2]

theorem evenCriterion :
    (∃ n, 4≤n ∧ Even n ∧ ∃ t, Stops (step (.control false true))
      (input (.control false true) n) t) ↔ ∃ n, BadEven n := by
  constructor
  · rintro ⟨n,b,e,t,g⟩
    exact ⟨n,b,e,fun p q hp hq eq =>
      ((negativeIff n b).mp ⟨t,g⟩) ⟨p,q,hp,hq,eq⟩⟩
  · rintro ⟨n,b,e,bad⟩
    refine ⟨n,b,e,(negativeIff n b).mpr ?_⟩
    rintro ⟨p,q,hp,hq,eq⟩
    exact bad _ _ hp hq eq

end TM104.Switch
#print axioms TM104.Switch.result
#print axioms TM104.Switch.switchIff
#print axioms TM104.Switch.timeBound
#print axioms TM104.Switch.evenCriterion
