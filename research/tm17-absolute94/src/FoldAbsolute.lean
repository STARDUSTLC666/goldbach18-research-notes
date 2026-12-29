import FoldResult
/-!
# Fold17 on a tape with absolute coordinates

The public 17-state task indexes cells relative to the head.
Here even a joint translation of the head and tape is distinguishable.
We prove equivalence of the two equality tests at every pair of times
on this one run. Such an equivalence is false for general machines.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
namespace TM17.Fold.Absolute
open Rows (Bad Has)

structure World where
  state : Fin 17
  head : ℤ
  tape : ℤ → Bool

def relative (x : World) : Config 17 := (x.state,fun i => x.tape (x.head+i))

def writeMove (x : World) (a : Move 17) : World :=
  ⟨a.2.2, x.head + if a.2.1 then 1 else -1, fun i => if i=x.head then a.1 else x.tape i⟩

def tick (x : World) : World :=
  let a := act program x.state (x.tape x.head)
  writeMove x (a.get (total x.state (x.tape x.head)))

def X : ℕ → World
  | 0 => ⟨0,0,fun _ => false⟩
  | t+1 => tick (X t)

theorem tick_eq {x : World} {a : Move 17}
    (e : act program x.state (x.tape x.head)=some a) : tick x=writeMove x a := by
  unfold tick
  apply congrArg (writeMove x)
  exact (Option.get_of_eq_some (total _ _) e)

theorem projection (x : World) :
    step program (relative x)=some (relative (tick x)) := by
  obtain ⟨⟨w,d,s⟩,g⟩ := Option.isSome_iff_exists.mp (total x.state (x.tape x.head))
  rw [tick_eq g]
  unfold step relative
  simp only [Int.add_zero]
  unfold act at g
  rw [g,Option.map_some]
  refine congrArg some (Prod.ext rfl ?_)
  funext i
  let m : ℤ := if d then 1 else -1
  change (if i+m=0 then w else x.tape (x.head+(i+m))) =
    (if x.head+m+i=x.head then w else x.tape (x.head+m+i))
  rw [show x.head+m+i=x.head+(i+m) by omega]
  split <;> split <;> first | rfl | omega

theorem projectTime (t : ℕ) : trace t=some (relative (X t)) := by
  induction t with
  | zero => rfl
  | succ t ih => exact once ih (projection _)

theorem determine {x y : World} (rel : relative x=relative y) (abs : x.head=y.head) : x=y := by
  have e : x.state=y.state := congrArg Prod.fst rel
  have f : x.tape=y.tape := by
    funext i
    have g := congrFun (congrArg Prod.snd rel) (i-x.head)
    change x.tape (x.head+(i-x.head))=y.tape (y.head+(i-x.head)) at g
    rwa [show x.head+(i-x.head)=i by omega,show y.head+(i-x.head)=i by omega] at g
  cases x;cases y
  simp_all only

theorem relativeAt {t : ℕ} {y : Config 17} (e : trace t=some y) :
    relative (X t)=y := Option.some.inj ((projectTime t).symm.trans e)

theorem nextHead {t : ℕ} {y : Config 17} {a : Move 17}
    (e : trace t=some y) (h : act program y.1 (y.2 0)=some a) :
    (X (t+1)).head=(X t).head + if a.2.1 then 1 else -1 := by
  rw [← relativeAt e] at h
  simp only [relative,Int.add_zero] at h
  rw [X,tick_eq h]
  rfl

theorem forward {t q : ℕ} (g : trace t=some (pair 1 q)) : X t=X (t+2) := by
  have a := once g (swapSteps (signalPair q)).1
  have b := once a (swapSteps (signalPair q)).2
  refine determine ((relativeAt g).trans (relativeAt b).symm) ?_
  have l : (X (t+1)).head=(X t).head+(-1) :=
    nextHead (a:=(false,false,12)) g rfl
  have r : (X (t+2)).head=(X (t+1)).head+1 :=
    nextHead (a:=(true,true,1)) a rfl
  omega

theorem backward {t q : ℕ} (g : trace t=some (mirror (pair 1 q))) : X t=X (t+2) := by
  have a := once g (swapSteps (signalPair q)).2
  have b := once a (swapSteps (signalPair q)).1
  refine determine ((relativeAt g).trans (relativeAt b).symm) ?_
  have r : (X (t+1)).head=(X t).head+1 :=
    nextHead (a:=(true,true,1)) g rfl
  have l : (X (t+2)).head=(X (t+1)).head+(-1) :=
    nextHead (a:=(false,false,12)) a rfl
  omega

theorem fromTwo {t : ℕ} (e : X t=X (t+2)) (k : ℕ) : X t=X (t+2*k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [show t+2*(k+1)=t+2*k+1+1 by omega,X,X,←ih]
    exact e

theorem compareLT {i j : ℕ} (h : i<j) : X i=X j ↔ trace i=trace j := by
  constructor
  · intro e
    rw [projectTime,projectTime j,e]
  intro e
  obtain ⟨even,_,_,a⟩ := (classify i j h).mp e
  have short : X i=X (i+2) := a.elim forward backward
  have g := fromTwo short ((j-i)/2)
  rwa [show i+2*((j-i)/2)=j by omega] at g

theorem compare (i j : ℕ) : X i=X j ↔ trace i=trace j := by
  rcases lt_trichotomy i j with h|h|h
  · exact compareLT h
  · subst j;exact iff_of_true rfl rfl
  rw [eq_comm,compareLT h,eq_comm]

theorem injectiveIff : Function.Injective X ↔ ∀ n : ℕ, 4≤n → n%2=0 → Has n := by
  rw [←nonrepeatIff]
  constructor
  · exact fun inj i j h e => (Nat.ne_of_lt h) (inj ((compare i j).mpr e))
  intro no i j e
  have same := (compare i j).mp e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (no i j lt same).elim
  · exact eq
  exact (no j i gt same.symm).elim

theorem twoCycle : (∃ t, X t=X (t+2)) ↔ ∃ n, Bad n := by
  simp only [compare]
  exact correctCycle.2.1

theorem classifyRepeat {i j : ℕ} (lt : i<j) (e : X i=X j) :
    X i=X (i+2) ∧ X i≠X (i+1) ∧ (j-i)%2=0 ∧
    ∃ n, Least n ∧ n≤i+1 := by
  have r := (compare i j).mp e
  obtain ⟨even,_,_,pairOrMirror⟩ := (classify i j lt).mp r
  refine ⟨pairOrMirror.elim forward backward,?_,even,timed lt r⟩
  intro h
  have := ((classify i (i+1) (by omega)).mp ((compare _ _).mp h)).1
  omega

theorem readLeast (q : ℕ) :
    (∃ t, relative (X t)=pair 1 q) ↔ Least (q+1) := by
  rw [←readsLeast]
  simp only [projectTime,Option.some.injEq]

end TM17.Fold.Absolute
#print axioms TM17.Fold.Absolute.projection
#print axioms TM17.Fold.Absolute.compare
#print axioms TM17.Fold.Absolute.injectiveIff
#print axioms TM17.Fold.Absolute.twoCycle
#print axioms TM17.Fold.Absolute.classifyRepeat
#print axioms TM17.Fold.Absolute.readLeast
