import Boundary
import PatchSieve
import Symmetry
/-! Consequence for the actual public time bound, at an arbitrary offset.
The four combinations of reflection and complement are included. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
namespace Cut104.Site
open ZeroStart

abbrev Config := Fin 16 × (ℤ → Bool)
abbrev Row := Option (Bool × Bool × Fin 16) × Option (Bool × Bool × Fin 16)
def asMachine (M : Fin 16 → Row) : Machine 16 :=
  fun s b => if b then (M s).2 else (M s).1
def step (m : Machine 16) (c : Config) : Option Config :=
  (m c.1 (c.2 0)).map fun (w,d,q) => (q,shift c.2 w d)
def start : Config := (0,fun _ => false)
def spec (m : Machine 16) :=
  let haltAt := Stops (step m) start
  ((∃ t, haltAt t) ↔ ∃ n, BadEven n) ∧
  (∀ t, haltAt t → ∃ n, BadEven n ∧ n ≤ 2*t+4)

def visit (m : Machine 16) (k : ℕ) (g : Bool × Bool) :=
  ∃ c, iter (step m) start k=some c ∧ plays m c.1 c.2 (prefix200.map (move g))

theorem forcedRecode (m : Machine 16) (h : hole m) (g : Bool × Bool) (a : Act) :
    ¬ occurs m (prefix200.map (move g) ++ [a]) := by
  rintro ⟨s,x,p⟩
  have e : (prefix200 ++ [move g a]).map (move g)=prefix200.map (move g) ++ [a] := by
    simp [move,twice]
  rw [←e] at p
  exact forced16 _ (stillHole m h g) _ ⟨_,_,transfer g m s x _ p⟩

theorem reached (m : Machine 16) (s : Fin 16) (x : ℤ → Bool) (w : Word)
    (p : plays m s x w) :
    ∃ y, iter (step m) (s,x) w.length=some y ∧
      (∀ a : Act, plays m y.1 y.2 [a] → plays m s x (w++[a])) := by
  induction w generalizing s x with
  | nil => exact ⟨(s,x),rfl,fun _ h => h⟩
  | cons a w ih =>
    obtain ⟨t,e,b⟩ := p
    obtain ⟨y,u,c⟩ := ih _ _ b
    refine ⟨y,?_,fun d g => ⟨t,e,c d g⟩⟩
    rw [List.length_cons, Nat.add_comm,iter_add]
    have first : iter (step m) (s,x) 1 = some (t,shift x a.1 a.2) := by
      change step m (s,x)=_
      simp [step,e]
    rw [first]
    exact u

theorem halts {m : Machine 16} {k : ℕ} {g : Bool × Bool}
    (h : hole m) (v : visit m k g) : Stops (step m) start (k+200) := by
  obtain ⟨⟨s,x⟩,e,p⟩ := v
  obtain ⟨y,t,ext⟩ := reached m s x _ p
  rw [List.length_map,boundary.1] at t
  refine ⟨y,by rw [iter_add,e];exact t,?_⟩
  unfold step
  cases f : m y.1 (y.2 0) with
  | none => rfl
  | some a =>
    obtain ⟨w,d,q⟩ := a
    exact False.elim (forcedRecode m h g (w,d) ⟨s,x,ext _ ⟨q,f,True.intro⟩⟩)

theorem after488 {m : Machine 16} {k : ℕ} {g : Bool × Bool}
    (h : hole m) (v : visit m k g)
    (bound : ∀ t, Stops (step m) start t → ∃ n, BadEven n ∧ n ≤ 2*t+4) :
    488 < k := by
  obtain ⟨n,b,l⟩ := bound _ (halts h v)
  have := QuickStream.Patch.lower b
  omega

theorem criterion {m : Machine 16} {k : ℕ} {g : Bool × Bool}
    (v : visit m k g) (early : k ≤ 488) :
    spec m ↔ (∀ q b, m q b≠none) ∧ ∀ n, ¬BadEven n := by
  have no : (∀ q b, m q b≠none) → ∀ t, ¬ Stops (step m) start t := by
    rintro full t ⟨y,_,e⟩
    apply full y.1 (y.2 0)
    simpa [step] using e
  constructor
  · intro ok
    have full : ∀ q b, m q b≠none :=
      fun q b miss => Nat.not_lt.mpr early (after488 ⟨q,b,miss⟩ v ok.2)
    refine ⟨full,?_⟩
    intro n g
    obtain ⟨t,d⟩ := ok.1.mpr ⟨n,g⟩
    exact no full t d
  · rintro ⟨full,all⟩
    exact ⟨⟨fun ⟨t,b⟩ => (no full t b).elim,fun ⟨n,b⟩ => (all n b).elim⟩,
      fun t b => (no full t b).elim⟩

/-- Statement retrieved from the public 16-state task. -/
def publicGoal : Prop := by
  exact (
    let Config := Fin 16 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 16
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 16 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )

theorem publicForm : publicGoal ↔ ∃ M : Fin 16 → Row, spec (asMachine M) := by rfl

end Cut104.Site
#print axioms Cut104.Site.publicForm
#print axioms Cut104.Site.halts
#print axioms Cut104.Site.after488
#print axioms Cut104.Site.criterion
