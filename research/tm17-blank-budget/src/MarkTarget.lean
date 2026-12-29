import MarkCompiler
import Mathlib.Logic.Equiv.Basic
/-! Exact first-mark form of the 17-state task and concrete sufficient
routes requiring a single occupied cell followed by a finite halt. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Budget
open Rows
variable {k m t : ℕ} {M : Machine k} {x : Config k}

def relabel (e : Equiv.Perm (Fin k)) (x : Config k) : Config k := (e x.1,x.2)
def renameMove (e : Equiv.Perm (Fin k)) (a : Move k) : Move k := (a.1,a.2.1,e a.2.2)
def rename (e : Equiv.Perm (Fin k)) (M : Machine k) : Machine k :=
  fun s => ((M (e.symm s)).1.map (renameMove e),(M (e.symm s)).2.map (renameMove e))

theorem renameStep (e : Equiv.Perm (Fin k)) (M : Machine k) (x : Config k) :
    step (rename e M) (relabel e x)=(step M x).map (relabel e) := by
  simp only [step,rename,relabel,Equiv.symm_apply_apply]
  by_cases h : x.2 0=true
  · simp only [h,ite_true];cases (M x.1).2 <;> rfl
  simp only [Bool.eq_false_iff.mpr h,Bool.false_eq_true,ite_false];cases (M x.1).1 <;> rfl

theorem renameRun (e : Equiv.Perm (Fin k)) (M : Machine k) (x : Config k) (t : ℕ) :
    run (rename e M) (relabel e x) t=(run M x t).map (relabel e) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run (rename e M) (relabel e x) t).bind _=((run M x t).bind _).map _
    rw [ih]
    cases run M x t with
    | none => rfl
    | some z => exact renameStep e M z

theorem renameHalt (e : Equiv.Perm (Fin k)) (h : HaltAt M x t) :
    HaltAt (rename e M) (relabel e x) t := by
  obtain ⟨z,g,end'⟩ := h
  exact ⟨relabel e z,by rw [renameRun,g];rfl,by rw [renameStep,end'];rfl⟩

theorem fromState {P : Machine 17} {s : Fin 17} (g : HaltAt P (blank s) t)
    (le : m≤2*t+4) : Delay m := by
  have h := renameHalt (Equiv.swap s 0) g
  have e : relabel (Equiv.swap s 0) (blank s)=blank 0 := by simp [relabel,blank]
  rw [e] at h
  exact ⟨_,t,h,le⟩

set_option maxRecDepth 16384 in
theorem notSmall (bad : Bad m) : 38≤m := by
  have cert : ∀ n : Fin 38, 4≤n.val → n.val%2=0 →
      ∃ p : Fin 38, p.val≤n.val ∧ p.val.Prime ∧ (n.val-p.val).Prime := by
    decide +kernel
  by_contra! small
  obtain ⟨p,le,a,b⟩ := cert ⟨m,small⟩ bad.1 (Nat.even_iff.mp bad.2.1)
  exact bad.2.2 _ _ a b (Nat.add_sub_of_le le)

/-- The initialization witness is at most 17 successful blank steps.
The subsequent single mark is always at −1 in head-relative coordinates. -/
def PaidMark (m : ℕ) : Prop :=
  ∃ P : Machine 17, ∃ d q t,
    Boot P 0 d q ∧ HaltAt P (mark q) t ∧ m≤2*(d+1+t)+4

theorem delayMark (bad : Bad m) : Delay m ↔ PaidMark m := by
  constructor
  · rintro ⟨P,t,hit,le⟩
    have := notSmall bad
    obtain ⟨N,d,q,u,boot,stop,e⟩ := (markEquivalent 17 t (by omega)).mp ⟨P,hit⟩
    exact ⟨N,d,q,u,boot,stop,by omega⟩
  rintro ⟨P,d,q,t,boot,hit,le⟩
  exact ⟨P,_,(haltSuffix boot.start).mpr hit,le⟩

theorem exactMarkGoal : PublicGoal ↔ ∀ m, Least m → PaidMark m := by
  rw [leastCriterion]
  exact forall_congr' (fun _ => imp_congr_right (fun h => delayMark h.1))

def Sixteen (m : ℕ) : Prop :=
  ∃ P : Machine 16, ∃ q t, HaltAt P (mark q) t ∧ m≤2*t+6

theorem useSixteen (h : Sixteen m) : Delay m := by
  obtain ⟨P,q,t,hit,le⟩ := h
  exact ⟨_,_,(compileMark P q t).mpr hit,by omega⟩

/-- The state can be reused if its zero action is already the desired
first move, or if that action is never read, including the stop instant. -/
def Reusable (m : ℕ) : Prop :=
  ∃ P : Machine 17, ∃ q s t, HaltAt P (mark q) t ∧ m≤2*t+6 ∧
    ((P s).1=some (true,true,q) ∨ avoid P (mark q) s t)

theorem useSlot (h : Reusable m) : Delay m := by
  obtain ⟨P,q,s,t,hit,le,slot⟩ := h
  rcases slot with act|free
  · have g : run P (blank s) 1=some (mark q) := markStep act
    exact fromState ((haltSuffix g).mpr hit) (by omega)
  exact fromState (reuseHalt free hit) (by omega)

theorem markBranches {α : Type} (cover : ℕ → α → Prop)
    (split : ∀ m, Least m → ∃ i, cover m i)
    (paid : ∀ i m, Least m → cover m i → Sixteen m ∨ Reusable m ∨ PaidMark m) :
    PublicGoal := by
  apply branches cover split
  intro i n h c
  rcases paid i n h c with a|a|a
  · exact useSixteen a
  · exact useSlot a
  exact (delayMark h.1).mpr a

end TM17.Budget
#print axioms TM17.Budget.notSmall
#print axioms TM17.Budget.delayMark
#print axioms TM17.Budget.exactMarkGoal
#print axioms TM17.Budget.useSixteen
#print axioms TM17.Budget.useSlot
#print axioms TM17.Budget.markBranches
