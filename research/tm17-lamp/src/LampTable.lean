import LampOrbit
import LampWindow
/-! The 16 rows, numbered from zero. In each row the action on
zero precedes the action on one. The old C is now A and Q is P.
1LP0LJ_0LE0RB_1RC1RK_0RO1LA_1LG---_0RF1LM_0LG1LH_0LH0LI_0RC1RL_0RI0LP_1RN1RD_0RL1RF_1LG1RB_0RN0RB_1LO1LJ_1LI1LP
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Phase.Lamp
abbrev Act := Option (Move 16)

def family (u v w : Act) : Machine 16
  | 0 => (u,w)
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (true,true,2),some (true,true,10))
  | 3 => (some (false,true,14),v)
  | 4 => (some (true,false,6),none)
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,2),some (true,true,11))
  | 9 => (some (false,true,8),some (false,false,15))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,14),some (true,false,9))
  | _ => (some (true,false,8),some (true,false,15))

def machine := family (some (true,false,15)) (some (true,false,0)) (some (false,false,9))

theorem oneStop : ∀ i b, act machine i b = none ↔ i=4 ∧ b=true := by decide +kernel

def up (j : Fin 16) : Fin 17 := if j=15 then 16 else flip 2 j.castSucc
def moveUp (a : Move 16) : Move 17 := (a.1,a.2.1,up a.2.2)
def castOp (a : Act) := a.map moveUp
def raised (z : Config 16) : Config 17 := (up z.1,z.2)

theorem valid (a : Act) : ok (castOp a) := by
  rcases a with _|⟨x,d,j⟩
  · decide
  exact (show ∀ i, up i ≠ 15 by decide +kernel) j ∘ Option.some.inj

theorem sameAct (u v w : Act) (j : Fin 16) (b : Bool) :
    act (core (castOp u) (castOp v) (castOp w)) (up j) b =
      castOp (act (family u v w) j b) := by
  fin_cases j <;> cases b <;> rfl

theorem sameStep (u v w : Act) (z : Config 16) :
    step (core (castOp u) (castOp v) (castOp w)) (raised z) =
      (step (family u v w) z).map raised := by
  change (act _ (up z.1) (z.2 0)).map _ = ((act _ z.1 (z.2 0)).map _).map _
  rw [sameAct]
  cases act (family u v w) z.1 (z.2 0) <;> rfl

theorem sameRun (u v w : Act) (s : Fin 16) (t : ℕ) :
    run (core (castOp u) (castOp v) (castOp w)) (blank (up s)) t =
      (run (family u v w) (blank s) t).map raised := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add (family _ _ _),ih]
    cases run (family u v w) (blank s) t with
    | none => rfl
    | some z => exact sameStep u v w z

def readLabel (i : Fin 17) : Fin 16 :=
  if i=16 then 15 else ⟨(flip 2 i).val%16,by omega⟩
def smaller (z : Config 17) : Config 16 := (readLabel z.1,z.2)

theorem cancel (z : Config 16) : smaller (raised z)=z :=
  Prod.ext ((show ∀ i, readLabel (up i)=i by decide +kernel) z.1) rfl

theorem transfer16 (t : ℕ) :
    run machine (blank 0) t = (run (table winner) (blank 2) t).map smaller := by
  have h : run (table winner) (blank 2) t=(run machine (blank 0) t).map raised :=
    sameRun (some (true,false,15)) (some (true,false,0)) (some (false,false,9)) 0 t
  rw [h]
  cases run machine (blank 0) t with
  | none => rfl
  | some z => exact congrArg some (cancel z).symm

def ready (p q : ℕ) (l r : Bits) := smaller (view (point p q l r))
theorem exactStart : run machine (blank 0) 116 = some (ready 3 3 [] []) := by
  rw [transfer16,boots]
  rfl

theorem firstSplit : run machine (blank 0) 248=some (smaller (view (out 6 1 [] []))) := by
  rw [transfer16,firstExit];rfl

theorem stuck :
    run machine (blank 0) 597=some (smaller (Shift.epoch 3 leftOver)) := by
  rw [transfer16,leaves];rfl

theorem defined (t : ℕ) : run machine (blank 0) t≠none := by
  rw [transfer16,Ne,Option.map_eq_none_iff]
  exact neverStops _

theorem distinct16 {i j : ℕ} (lt : i<j) : run machine (blank 0) i ≠ run machine (blank 0) j := by
  intro h
  have aux (t : ℕ) : run (table winner) (blank 2) t=(run machine (blank 0) t).map raised :=
    sameRun (some (true,false,15)) (some (true,false,0)) (some (false,false,9)) 0 t
  apply noCycle lt
  rw [aux,aux,h]

theorem retract (a : Act) :
    (castOp a).map (fun m => (m.1,m.2.1,readLabel m.2.2))=a := by
  rcases a with _|⟨x,d,j⟩
  · rfl
  change some (x,d,readLabel (up j))=_
  rw [(show ∀ i, readLabel (up i)=i by decide +kernel) j]

/-- This searches all 65³ completions of A0,D1,A1 and all starting labels.
The local target may have arbitrary outer contexts. -/
theorem unique16 {u v w : Act} {s : Fin 16} {p t : ℕ} {l r : Bits}
    (big : 3≤p) (le : t≤116)
    (entry : run (family u v w) (blank s) t=some (ready p 3 l r)) :
    s=0 ∧ family u v w=machine ∧ t=116 := by
  have e : run (core (castOp u) (castOp v) (castOp w)) (blank (up s)) t =
      some (view (point p 3 l r)) := by
    rw [sameRun,entry]
    rfl
  obtain ⟨i,a,b,c,y⟩ := sharp (valid u) (valid v) (valid w)
    ((show ∀ x, up x≠15 by decide +kernel) s) big le e
  have e0 := (show ∀ x, up x=2 → x=0 by decide +kernel) s i
  refine ⟨e0,?_,y⟩
  have u0 := retract u
  have v0 := retract v
  have w0 := retract w
  rw [a] at u0
  rw [b] at v0
  rw [c] at w0
  rw [←u0,←v0,←w0]
  rfl

end TM17.Phase.Lamp
#print axioms TM17.Phase.Lamp.oneStop
#print axioms TM17.Phase.Lamp.exactStart
#print axioms TM17.Phase.Lamp.firstSplit
#print axioms TM17.Phase.Lamp.stuck
#print axioms TM17.Phase.Lamp.defined
#print axioms TM17.Phase.Lamp.distinct16
#print axioms TM17.Phase.Lamp.unique16
