import Prefix107
import StreamResult
/-! Forward simulation of Quick16 before a report. The source state
need not determine the target state. For a split F one extra bit of
context selects a valid copy. The two copies agree on a zero. -/
set_option autoImplicit false
set_option maxHeartbeats 280000000
set_option maxRecDepth 45000
namespace Shape107
open QuickStream ZeroStart
abbrev V := Fin 8
def ready (s : S) (z a b : Bool) : Prop :=
  (s=0 → b=false → a=false) ∧
  (s=2 → b=false → a=false → z=false) ∧
  (s=3 → a=false)
instance (s : S) (z a b : Bool) : Decidable (ready s z a b) := by unfold ready;infer_instance

def seats (v : V) (s : S) (a b c : Bool) : List S :=
  if s=2 ∧ b=true then [2,13]
  else if s=12 then
    if c then
      if v.val<4 then [12] else if b then [0] else if v.val%2=0 then [3] else [10]
    else if v.val<2 then [12] else [0]
  else if s=5 ∧ 4≤v.val then
    if b then [if (v.val<6) = (a=true) then 12 else 5] else [5,12]
  else [s]

def lane (v : V) (x : X) := op v x.1 (x.2 0)
def inkDir (p : Instr S) := (p.1,p.2.1)
def place (f : ℤ → Bool) (r : Instr S) : X :=
  (r.2.2,fun i =>
    let j := i+(if r.2.1 then 1 else -1)
    if j=0 then r.1 else f j)
def step (v : V) (x : X) : X := place x.2 (lane v x)
def atTime (v : V) (t : ℕ) : X := (step v)^[t] start
def emit (v : V) (t : ℕ) := inkDir (lane v (atTime v t))
def action (x : X) := inkDir (table x.1 (x.2 0))
def aligns (v : V) (x y : X) : Prop :=
  x.2=y.2 ∧ ready x.1 (x.2 (-2)) (x.2 (-1)) (x.2 0) ∧
    y.1 ∈ seats v x.1 (x.2 (-1)) (x.2 0) (x.2 1)

theorem initial (v : V) : aligns v start start := by
  refine ⟨rfl,?_,?_⟩
  · simp [ready,start]
  · simp [start,seats]

theorem checkLocal : ∀ v : V, ∀ s : S, ∀ z a b c d : Bool,
    ready s z a b → ¬ (s=12 ∧ b=false ∧ c=false) →
    ∀ i ∈ seats v s a b c,
    let r := table s b
    let t := op v i b
    inkDir r=inkDir t ∧
    (if r.2.1 then
       ready r.2.2 a r.1 c ∧ t.2.2 ∈ seats v r.2.2 r.1 c d
     else
       (∀ w : Bool, ready r.2.2 w z a) ∧ t.2.2 ∈ seats v r.2.2 z a r.1) := by
  decide +kernel

theorem next {v : V} {x y : X} (h : aligns v x y) (g : ¬alarm x) :
    action x=inkDir (lane v y) ∧ aligns v (go x) (step v y) := by
  obtain ⟨s,f⟩ := x
  obtain ⟨i,r⟩ := y
  obtain ⟨a,b,c⟩ := h
  change f=r at a
  subst r
  have p := checkLocal v s (f (-2)) (f (-1)) (f 0) (f 1) (f 2) b g i c
  change inkDir (table s (f 0))=inkDir (op v i (f 0)) ∧
    aligns v (place f (table s (f 0))) (place f (op v i (f 0)))
  cases hr : table s (f 0) with
  | mk w r =>
    obtain ⟨l,q⟩ := r
    cases ht : op v i (f 0) with
    | mk u t =>
      obtain ⟨j,k⟩ := t
      simp only [hr,ht,inkDir,Prod.mk.injEq] at p
      obtain ⟨⟨rfl,rfl⟩,p⟩ := p
      cases l
      · refine ⟨rfl,rfl,?_,?_⟩
        · simpa [place] using (p.1 (f (-3)))
        · simpa [place] using p.2
      · refine ⟨rfl,rfl,?_⟩
        simpa [place] using p

theorem time_succ (v : V) (t : ℕ) : atTime v (t+1)=step v (atTime v t) :=
  Function.iterate_succ_apply' _ _ _
theorem trace_succ (t : ℕ) : trace (t+1)=go (trace t) := Function.iterate_succ_apply' _ _ _

theorem original (s : S) (b : Bool) : op 0 s b=table s b := by
  have h : ∀ i : S, ∀ c, op 0 i c=table i c := by decide +kernel
  exact h s b

theorem origin (t : ℕ) : atTime 0 t=trace t := by
  have e : step 0=go := by
    funext x
    exact congrArg (place x.2) (original x.1 (x.2 0))
  unfold atTime
  rw [e];rfl

theorem emits (t : ℕ) : emit 0 t=action (trace t) := by
  rw [emit,origin];exact congrArg inkDir (original _ _)
end Shape107
#print axioms Shape107.next
#print axioms Shape107.origin
