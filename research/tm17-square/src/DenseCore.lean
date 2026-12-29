import SplitLine

/-!
Compress the Split controller by identifying E with M.  The new table
has sixteen states and one freely chosen instruction.  We retain the
letter E as state 4 for the old Q, and keep M as state 12.
The old E1 was undefined.  Successful old transitions are preserved
even on the sections of code that use E0 and M0.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Dense

abbrev Hole := Option (Move 16)

def table (o : Hole) : Machine 16
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,false,1),some (false,true,2))
  | 3 => (some (false,true,14),some (true,false,15))
  | 4 => (some (false,false,15),some (true,true,2))
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,9),some (true,true,4))
  | 10 => (some (true,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (o,some (true,true,12))
  | _ => (some (false,false,9),some (true,false,15))

def rename (s : Fin 17) : Fin 16 :=
  if s = 4 then 12 else if h : s.val<16 then ⟨s.val,h⟩ else 4

def project (x : Config 17) : Config 16 := (rename x.1, x.2)

def input (p q : ℕ) := project (Split.pair' p q)
def output (p q : ℕ) := project (Split.signal p q)
def edge (n : ℕ) := project (Split.terminal n)

theorem cells :
    ∀ (s : Fin 17) (b : Bool) (a : Move 17),
      act (Split.table none) s b=some a →
      ∀ o : Hole, act (table o) (rename s) b=some (a.1,a.2.1,rename a.2.2) := by
  have g : ∀ (s : Fin 17) (b : Bool),
      act (Split.table none) s b=none ∨
        ((act (Split.table none) s b).map (fun a => (a.1,a.2.1,rename a.2.2)) =
         act (table none) (rename s) b ∧ (rename s≠14 ∨ b=true)) := by
    decide
  intro s b a h o
  specialize g s b
  rw [h] at g
  obtain ⟨k,d⟩ := g.resolve_left (by simp)
  have e : ∀ (u : Fin 16) (v : Bool), (u≠14 ∨ v=true) →
      act (table o) u v = act (table none) u v := by
    intro u v hv
    by_cases eq : u=14
    · rw [eq,hv.resolve_left (by omega)]
      rfl
    have z : table o u=table none u := by
      unfold table
      split <;> first | rfl | contradiction
    unfold act
    rw [z]
  exact (e _ _ d).trans k.symm

variable {x y : Config 17} {i t : ℕ}

theorem stepProject (o : Hole) (h : step (Split.table none) x=some y) :
    step (table o) (project x)=some (project y) := by
  change (act (Split.table none) x.1 (x.2 0)).map _=some y at h
  cases e : act (Split.table none) x.1 (x.2 0) with
  | none => rw [e] at h; contradiction
  | some a =>
    rw [e] at h
    have hy := Option.some.inj h
    rw [←hy]
    unfold step
    change (act (table o) (rename x.1) (x.2 0)).map _=_
    rw [cells _ _ _ e o]
    rfl

theorem path (o : Hole) (h : run (Split.table none) x t=some y) :
    run (table o) (project x) t=some (project y) := by
  induction t generalizing y with
  | zero => rw [←Option.some.inj h];rfl
  | succ t ih =>
    rw [run_add] at h ⊢
    cases g : run (Split.table none) x t with
    | none => rw [g] at h; contradiction
    | some z =>
      rw [g] at h
      rw [ih g]
      exact stepProject o h

theorem atEdge (o : Hole) (q : ℕ) :
    step (table o) (input 1 q)=some (edge (1+q)) :=
  path o (Split.atBoundary none q)

theorem back (o : Hole) (q : ℕ) :
    step (table o) (edge (1+q))=some (input 1 q) := by
  have r : (edge (1+q)).2 0=true := by apply decide_eq_true;omega
  unfold step
  rw [r]
  change some ((1:Fin 16),fun i : ℤ =>
    if i+1=0 then true else (edge (1+q)).2 (i+1))=_
  apply congrArg some
  refine Prod.ext rfl ?_
  funext k
  change (if k+1=0 then true else (Split.terminal (1+q)).2 (k+1))=(Split.pair' 1 q).2 k
  simp only [Split.pair',Split.terminal]
  split
  · symm;apply decide_eq_true;omega
  rw [decide_eq_decide]
  omega

theorem cycle (o : Hole) (n : ℕ) (h : 1≤n) :
    run (table o) (edge n) 2=some (edge n) := by
  obtain ⟨q,rfl⟩ : ∃ q,n=1+q := ⟨n-1,by omega⟩
  change (step (table o) (edge (1+q))).bind (step (table o))=_
  rw [back]
  exact atEdge o q

theorem stop (p q : ℕ) : step (table none) (output p q)=none := by
  have r : (output p q).2 0=false := Split.signalRead _ _
  unfold step
  rw [r]
  rfl

end TM17.Dense
#print axioms TM17.Dense.cells
#print axioms TM17.Dense.path
#print axioms TM17.Dense.cycle
#print axioms TM17.Dense.stop
