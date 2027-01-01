import OneWire
/-! A symbolic local checker. Unknown cells branch when first read.
Stored cells are shifted by the actual movement of the head. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace QuickStream.Wire
open ZeroStart
abbrev Letter := Q × Bool
abbrev Shadow := Int → Option Bool
abbrev Channel := Letter → Bool

def point (t : Nat) : Letter := ((trace t).1,(trace t).2 0)
def window (t : Nat) : Nat → List Letter
  | 0 => []
  | n+1 => point t :: window (t+1) n

def update (a : Act) (v : Shadow) : Shadow := fun i =>
  let j := i+(if a.2.1 then 1 else -1)
  if j=0 then some a.1 else v j

def compatible (v : Shadow) (x : X) :=
  ∀ i, v i=none ∨ v i=some (x.2 i)
theorem updateOk (v : Shadow) (x : X) (h : compatible v x) :
    compatible (update (table x.1 (x.2 0)) v) (go x) := by
  intro i
  unfold update go
  dsimp only
  split <;> split
  · exact Or.inr rfl
  · exact h _
  · exact Or.inr rfl
  exact h _

def check : Nat → Q → Shadow → (List Letter → Bool) → Bool
  | 0,_,_,p => p []
  | n+1,q,v,p =>
    let branch := fun b =>
      let a := table q b
      check n a.2.2 (update a v) (fun l => p ((q,b)::l))
    match v 0 with
    | none => branch false && branch true
    | some b => branch b

theorem checkOk (n t : Nat) (v : Shadow) (h : compatible v (trace t)) (p : List Letter → Bool)
    (ok : check n (trace t).1 v p=true) : p (window t n)=true := by
  induction n generalizing t v p with
  | zero => exact ok
  | succ n ih =>
    have h' : compatible (update (table (trace t).1 ((trace t).2 0)) v) (trace (t+1)) := by
      rw [next]
      exact updateOk _ _ h
    apply ih (t+1) _ h' (fun l => p (point t::l))
    rw [check] at ok
    rcases h 0 with u|u
    · simp only [u,Bool.and_eq_true] at ok
      rw [next]
      unfold go point
      cases (trace t).2 0
      · exact ok.1
      exact ok.2
    rw [u] at ok
    rw [next]
    exact ok

def certified (n : Nat) (p : List Letter → Bool) : Prop :=
  ∀ q, check n q (fun _ => none) p=true

theorem useCheck {n : Nat} {p : List Letter → Bool} (s : certified n p) (t : Nat) :
    p (window t n)=true := checkOk n t _ (fun _ => Or.inl rfl) p (s _)

theorem getWindow (t n i : Nat) (lt : i < n) :
    (window t n).getD i (0,false) = point (t+i) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [show t+(i+1)=t+1+i by omega]
      exact ih _ _ (by omega)

def trig (a b : Letter) : Bool := a.1==15 && a.2 && b.1==12 && !b.2

theorem trigPattern : ∀ (q : Q) (b c : Bool),
    let a := table q b
    let y := table a.2.2 c
    trig (q,b) (a.2.2,c)=true ↔ (tag q=true ∧ tag a.2.2=false ∧ tag y.2.2=true) :=
  by decide +kernel

theorem trigIff (t : Nat) : trig (point t) (point (t+1))=true ↔ alarm (trace (t+1)) := by
  apply Iff.trans _ (localIff (trace t))
    |>.trans (by rw [next])
  unfold point
  rw [next]
  exact trigPattern _ _ _

def event (l : List Letter) (i : Nat) :=
  trig (l.getD i (0,false)) (l.getD (i+1) (0,false))

theorem eventIff (t n i : Nat) (le : i+1 < n) :
    event (window t n) i=true ↔ alarm (trace (t+i+1)) := by
  unfold event
  rw [getWindow _ _ _ (by omega),getWindow _ _ _ le,←Nat.add_assoc,trigIff]

def rd (a : Letter) := a.2
def wr (a : Letter) := (table a.1 a.2).1
def mv (a : Letter) := (table a.1 a.2).2.1

end QuickStream.Wire
#print axioms QuickStream.Wire.useCheck
#print axioms QuickStream.Wire.eventIff
