import StreamDeletion
/-! One physical bit of the control register. A permutation arranges
the chosen bit as the least significant bit, with initial state zero.
The pattern 101 is the entire alarm. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace QuickStream.Wire
open ZeroStart
abbrev Q := Fin 16

def label (q : Q) : Q :=
  match q.val with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 8 | 7 => 10
  | 8 => 5 | 9 => 7 | 10 => 12 | 11 => 9 | 12 => 14 | 13 => 11 | 14 => 13 | _ => 15

def back (q : Q) : Q :=
  match q.val with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 8 | 6 => 5 | 7 => 9
  | 8 => 6 | 9 => 11 | 10 => 7 | 11 => 13 | 12 => 10 | 13 => 14 | 14 => 12 | _ => 15

theorem inverse : (∀ q, back (label q)=q) ∧ (∀ q, label (back q)=q) := by decide +kernel

def relabel (x : X) : X := (label x.1,x.2)
def program (q : Q) (b : Bool) : Act :=
  let a := table (back q) b
  (a.1,a.2.1,label a.2.2)
def step (x : X) : X :=
  let a := program x.1 (x.2 0)
  (a.2.2,fun i =>
    let j := i + (if a.2.1 then 1 else -1)
    if j=0 then a.1 else x.2 j)
def state (t : Nat) : X := (step^[t]) start

theorem commute (x : X) : step (relabel x)=relabel (go x) := by
  simp only [step,relabel,program,go,inverse.1]

theorem next (t : Nat) : trace (t+1)=go (trace t) := runAdd start t 1

theorem same (t : Nat) : state t=relabel (trace t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a : state (t+1)=step (state t) := Function.iterate_succ_apply' step t start
    rw [a,ih,commute,next]

def bit (t : Nat) : Bool := decide ((state t).1.val % 2=1)
def tag (q : Q) : Bool := decide ((label q).val % 2=1)
theorem bitAt (t : Nat) : bit t = tag (trace t).1 := by
  unfold bit
  rw [same]
  rfl

def triple (a b c : Bool) := a=true ∧ b=false ∧ c=true
def mark (t : Nat) := triple (bit t) (bit (t+1)) (bit (t+2))

theorem pattern : ∀ (q : Q) (b c : Bool),
    let a := table q b
    let y := table a.2.2 c
    (tag q=true ∧ tag a.2.2=false ∧ tag y.2.2=true) ↔
    (a.2.2=12 ∧ c=false ∧ a.1=false) := by decide +kernel

theorem toM : ∀ (q : Q) (b : Bool),
    (table q b).2.2=12 → (table q b).2.1=false := by decide +kernel

theorem localIff (x : X) :
    triple (tag x.1) (tag (go x).1) (tag (go (go x)).1) ↔ alarm (go x) := by
  let a := table x.1 (x.2 0)

  have write : (go x).1=12 → (go x).2 1=a.1 := by
    intro e
    have m : a.2.1=false := toM _ _ e
    change (let j : Int := 1 + (if a.2.1 then 1 else -1)
            if j=0 then a.1 else x.2 j)=a.1
    rw [m]
    rfl
  apply (pattern x.1 (x.2 0) ((go x).2 0)).trans
  exact ⟨fun ⟨u,v,w⟩ => ⟨u,v,(write u).trans w⟩,
    fun ⟨u,v,w⟩ => ⟨u,v,(write u).symm.trans w⟩⟩

theorem detects (t : Nat) : mark t ↔ alarm (trace (t+1)) := by
  unfold mark
  rw [bitAt,bitAt,bitAt,next (t+1),next]
  exact localIff _

theorem allMarks : (∃ t, mark t) ↔ ∃ n, BadEven n := by
  rw [←signals]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(detects t).mp h⟩
  rintro ⟨t,h⟩
  cases t with
  | zero => exact False.elim (bootTime.2 0 (by decide) h)
  | succ t => exact ⟨t,(detects t).mpr h⟩

/- Every action and every adjacent pair of states occurs already in a
known early segment. This applies to the full state labels, hence to
any binary recoding as well. -/
theorem earlyAction (x : X) :
    ∃ u, u ≤ 185 ∧ (state u).1=x.1 ∧ (state u).2 0=x.2 0 := by
  obtain ⟨u,le,e,b⟩ := Deletion.coverage (back x.1) (x.2 0)
  refine ⟨u,le,?_⟩
  rw [same]
  exact ⟨(congrArg label e).trans (inverse.2 x.1),b⟩

theorem earlyPair (t : Nat) :
    ∃ u, u ≤ 185 ∧ (state u).1=(state t).1 ∧ (state (u+1)).1=(state (t+1)).1 := by
  obtain ⟨u,le,a,b⟩ := earlyAction (state t)
  refine ⟨u,le,a,?_⟩
  have suc (i : Nat) : (state (i+1)).1=(program (state i).1 ((state i).2 0)).2.2 := by
    rw [show state (i+1)=step (state i) from Function.iterate_succ_apply' step i start]
    rfl
  rw [suc,suc,a,b]

set_option maxRecDepth 8192 in
theorem noPair (f : Q → Q → Prop)
    (h : ∀ t, f (state t).1 (state (t+1)).1 → ∃ n, BadEven n ∧ n ≤ 2*(t+1)+4) :
    ∀ t, ¬f (state t).1 (state (t+1)).1 := by
  intro t a
  obtain ⟨i,le,p,q⟩ := earlyPair t
  have e := h i (by rwa [p,q])
  obtain ⟨n,b,w⟩ := e
  have l := Deletion.lower b
  by_cases g : n=376
  · exact b.2.2 3 373 (by decide) (by decide) (by omega)
  have k := b.2.1
  obtain ⟨j,eq⟩ := k
  omega

end QuickStream.Wire
#print axioms QuickStream.Wire.detects
#print axioms QuickStream.Wire.allMarks
#print axioms QuickStream.Wire.noPair
