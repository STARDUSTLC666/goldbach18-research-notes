import Lanes107
/-! Global equivalences on arbitrary initial tapes. The initial
three cells decide which split of the forward scan can be observed.
This compares the eight survivors of the 231-action test. -/
set_option autoImplicit false
set_option maxHeartbeats 400000000
set_option maxRecDepth 50000
namespace Shape107
open QuickStream ZeroStart
abbrev Tape := ℤ → Bool
def runOn (v : V) (f : Tape) (i : ℕ) : X := (step v)^[i] (0,f)
def out (v : V) (f : Tape) (i : ℕ) := inkDir (lane v (runOn v f i))
def equalOn (v w : V) (f : Tape) := ∀ i, out v f i=out w f i
def equivalent (v w : V) := ∀ f, equalOn v w f
def setup (v : V) (z a b : Bool) := b || !a || decide (v.val<4) || (z == decide (6≤v.val))
def safe (v : V) (s : S) (w z a b c : Bool) : Bool :=
  match s.val with
  | 0 => setup v z a b
  | 2 => b || a || !z
  | 3 => !z && !a
  | 4 => !c
  | 9 => !c || !a
  | 10 => !a
  | 12 => c
  | 14 => (!b || a || !z) && (!a || z || !w)
  | 15 => !b || a || !z
  | _ => true

-- For v=7 use model 6 as source. The different transient successors
-- D and K both read 0, followed by C and N both reading 1.
def source (v : V) : V := if v=7 then 6 else 2
def law (v : V) (s : S) (w z a b c : Bool) : Bool :=
  if v=7 then (s != 12 || !a) else safe v s w z a b c
def pairs (v : V) (s : S) (a b c : Bool) : List S :=
  if v=7 then
    if s=3 ∧ b=false ∧ c=true then [3,10]
    else if s=2 ∧ b=true then [2,13] else [s]
  else seats v s a b c

def link (v : V) (x y : X) : Prop :=
  x.2=y.2 ∧ law v x.1 (x.2 (-3)) (x.2 (-2)) (x.2 (-1)) (x.2 0) (x.2 1)=true ∧
    y.1 ∈ pairs v x.1 (x.2 (-1)) (x.2 0) (x.2 1)

theorem localTest : ∀ v : V, 2≤v.val → ∀ s : S, ∀ w z a b c : Bool,
    law v s w z a b c=true → ∀ i ∈ pairs v s a b c,
    let r := op (source v) s b
    let t := op v i b
    inkDir r=inkDir t ∧
    (if r.2.1 then
       ∀ d : Bool, law v r.2.2 z a r.1 c d=true ∧ t.2.2 ∈ pairs v r.2.2 r.1 c d
     else
       (∀ h : Bool, law v r.2.2 h w z a r.1=true) ∧ t.2.2 ∈ pairs v r.2.2 z a r.1) := by
  decide +kernel

theorem nextFree {v : V} (l : 2≤v.val) {x y : X} (h : link v x y) :
    inkDir (lane (source v) x)=inkDir (lane v y) ∧ link v (step (source v) x) (step v y) := by
  obtain ⟨s,f⟩ := x
  obtain ⟨i,r⟩ := y
  obtain ⟨a,b,c⟩ := h
  change f=r at a
  subst r
  have p := localTest v l s (f (-3)) (f (-2)) (f (-1)) (f 0) (f 1) b i c
  change inkDir (op (source v) s (f 0))=inkDir (op v i (f 0)) ∧
    link v (place f (op (source v) s (f 0))) (place f (op v i (f 0)))
  cases hr : op (source v) s (f 0) with
  | mk w r =>
    obtain ⟨j,q⟩ := r
    cases ht : op v i (f 0) with
    | mk u t =>
      obtain ⟨d,k⟩ := t
      simp only [hr,ht,inkDir,Prod.mk.injEq] at p
      obtain ⟨⟨rfl,rfl⟩,p⟩ := p
      cases j
      · refine ⟨rfl,rfl,?_,?_⟩
        · simpa [place] using p.1 (f (-4))
        · simpa [place] using p.2
      · refine ⟨rfl,rfl,?_⟩
        simpa [place] using p (f 2)

theorem paired (v : V) (l : 2≤v.val) (f : Tape)
    (g : law v 0 (f (-3)) (f (-2)) (f (-1)) (f 0) (f 1)=true) :
    equalOn (source v) v f := by
  intro i
  have h : link v (runOn (source v) f i) (runOn v f i) := by
    induction i with
    | zero =>
      refine ⟨rfl,g,?_⟩
      change (0 : S) ∈ pairs v 0 (f (-1)) (f 0) (f 1)
      by_cases e : v=7 <;> simp [pairs,seats,e]
    | succ i ih =>
      rw [runOn,runOn,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (nextFree l ih).2
  exact (nextFree l h).1

theorem eq23 : equivalent 2 3 := fun f => paired 3 (by decide) f (by simp [law,safe,setup])
theorem eq67 : equivalent 6 7 := fun f => paired 7 (by decide) f (by simp [law])

theorem needA (f : Tape) (n : ¬(f 0=false ∧ f (-1)=true ∧ f (-2)=true)) : equalOn 2 4 f := by
  apply paired 4 (by decide)
  cases a : f 0 <;> cases b : f (-1) <;> cases c : f (-2) <;> simp_all [law,safe,setup]

theorem needB (f : Tape) (n : ¬(f 0=false ∧ f (-1)=true ∧ f (-2)=false)) : equalOn 2 6 f := by
  apply paired 6 (by decide)
  cases a : f 0 <;> cases b : f (-1) <;> cases c : f (-2) <;> simp_all [law,safe,setup]
end Shape107
#print axioms Shape107.eq23
#print axioms Shape107.eq67
#print axioms Shape107.needA
#print axioms Shape107.needB
