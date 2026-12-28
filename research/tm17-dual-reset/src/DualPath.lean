import DualGuard
import Driver17
/-! A checked path remembers all positions except its final position.
An unbounded certificate consists of paths with strictly positive lengths.
All observation times refer to ordinary transitions. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Dual.Reset

def Good (o : Hole) (x : Config 17) (n : ℕ) : Prop :=
  ∃ y, run (table o) x n = some y ∧ clear y

structure Path (o : Hole) (n : ℕ) (x y : Config 17) : Prop where
  dest : run (table o) x n = some y
  pass : ∀ t < n, Good o x t

def Result (o : Hole) (x : Config 17) : Option ℕ → Prop
  | none => ∀ t, Good o x t
  | some n => ∃ y, Path o n x y ∧ clear y ∧ step (table o) y = none

def Outcome (o : Hole) := Result o (signal 7 5)

variable {o : Hole} {x y z : Config 17} {a b c : Tape 17} {n m : ℕ}

theorem Path.empty (o : Hole) (x : Config 17) : Path o 0 x x :=
  ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Path.passAfter (p : Path o n x y) (g : Good o y m) : Good o x (n+m) := by
  unfold Good
  rw [run_add,p.dest]
  exact g

theorem Path.join (p : Path o n x y) (q : Path o m y z) : Path o (n+m) x z := by
  refine ⟨by rw [run_add,p.dest];exact q.dest,?_⟩
  intro t h
  by_cases early : t<n
  · exact p.pass t early
  rw [show t=n+(t-n) by omega]
  exact p.passAfter (q.pass _ (by omega))

theorem Path.lift (p : Path o n x y) (f : Result o y none) : Result o x none := by
  intro t
  by_cases early : t<n
  · exact p.pass t early
  rw [show t=n+(t-n) by omega]
  exact p.passAfter (f (t-n))

theorem Path.stop (p : Path o n x (view b)) (e : safe b = true) (h : step (table o) (view b) = none) :
    Result o x (some n) := ⟨_,p,sound e,h⟩

theorem forever {P : Config 17 → Prop}
    (f : ∀ c, P c → ∃ d t, 0<t ∧ Path o t c d ∧ P d) (start : P x) :
    Result o x none := by
  intro i
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    obtain ⟨d,t,l,p,h⟩ := f x start
    by_cases early : i<t
    · exact p.pass _ early
    rw [show i=t+(i-t) by omega]
    exact p.passAfter (ih (i-t) (by omega) h)

theorem quiet (o : Hole) (g : Go (table idle) n a b) : Path o n (view a) (view b) := by
  have h := iterate_sound g
  refine ⟨(independence o h le_rfl).trans h,?_⟩
  intro t lt
  have p := (independence o h le_rfl).trans h
  rw [←Nat.add_sub_of_le lt.le,run_add] at p
  obtain ⟨z,e,_⟩ := Option.bind_eq_some_iff.mp p
  refine ⟨z,e,?_⟩
  intro p q _ _ eq
  apply avoids o h lt e
  rw [eq]
  exact ⟨.inl rfl,signalRead p q⟩

def tick (o : Hole) (a : Tape 17) : Option (Tape 17) :=
  if safe a then finiteStep (table o) a else none

def check (o : Hole) (n : ℕ) (a : Tape 17) : Option (Tape 17) :=
  Nat.rec (motive := fun _ => Option (Tape 17)) (some a)
    (fun _ prev => prev.bind (tick o)) n

theorem cert (o : Hole) (n : ℕ) (a b : Tape 17) (h : check o n a=some b) :
    Path o n (view a) (view b) := by
  induction n generalizing b with
  | zero =>
    change some a=some b at h
    cases h
    exact Path.empty o _
  | succ n ih =>
    change (check o n a).bind (tick o)=some b at h
    obtain ⟨w,g,k⟩ := Option.bind_eq_some_iff.mp h
    unfold tick at k
    split at k
    · next e =>
        apply (ih _ g).join
        refine ⟨iterate_sound (M := table o) (n := 1) (x := w) (y := b) k,?_⟩
        intro t l
        rw [show t=0 by omega]
        exact ⟨_,rfl,sound e⟩
    · contradiction

theorem Result.clearAll {v : Option ℕ} (h : Result o x v)
    (e : run (table o) x n = some z) : clear z := by
  have use : Good o x n → clear z := by
    rintro ⟨w,a,c⟩
    cases Option.some.inj (a.symm.trans e)
    exact c
  cases v with
  | none => exact use (h n)
  | some m =>
    obtain ⟨y,p,c,k⟩ := h
    rcases lt_trichotomy n m with lt|eq|gt
    · exact use (p.pass n lt)
    · rw [eq,p.dest] at e
      cases e
      exact c
    rw [show n=m+(1+(n-m-1)) by omega,run_add,p.dest] at e
    change run (table o) y (1+(n-m-1))=some z at e
    rw [run_add] at e
    change (step (table o) y).bind _=some z at e
    rw [k] at e
    contradiction

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.forever
#print axioms TM17.Dual.Reset.Result.clearAll
