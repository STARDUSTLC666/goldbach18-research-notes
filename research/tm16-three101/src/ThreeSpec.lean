import ThreeSparse
/-! Relabel I as 0. The sparse stream encodes the sequence of even numbers.
The same machine on a blank tape drifts to the right. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Three

def HaltAt {d : ℕ} (m : Machine d) (x : Config d) (t : ℕ) :=
  ∃ z, run m x t=some z ∧ step m z=none

theorem haltStep {d : ℕ} (m : Machine d) (x : Config d) (t : ℕ) :
    HaltAt m x t ↔ run m x t≠none ∧ run m x (t+1)=none := by
  rw [run_add]
  constructor
  · rintro ⟨z,g,e⟩
    rw [g]
    exact ⟨by simp,e⟩
  rintro ⟨ok,dead⟩
  cases e : run m x t with
  | none => contradiction
  | some z => rw [e] at dead;exact ⟨z,e,dead⟩

theorem haltExists {d : ℕ} (m : Machine d) (x : Config d) :
    (∃ t, HaltAt m x t) ↔ ∃ t, run m x t=none := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t+1,((haltStep m x t).mp h).2⟩
  rintro ⟨t,h⟩
  induction t with
  | zero => contradiction
  | succ i ih =>
    by_cases f : run m x i=none
    · exact ih f
    exact ⟨i,(haltStep m x i).mpr ⟨f,h⟩⟩

def swap (s : Fin 16) := if s=0 then (8:Fin 16) else if s=8 then 0 else s
theorem undo : ∀ s, swap (swap s)=s := by decide

section Relabel
variable {d : ℕ} (f : Fin 16 → Fin d) (g : Fin d → Fin 16)

def change (a : Move 16) : Move d := (a.1,a.2.1,f a.2.2)
def lift (x : Config 16) : Config d := (f x.1,x.2)
def image : Machine d := fun s =>
  ((table (g s)).1.map (change f),(table (g s)).2.map (change f))

variable (undoing : ∀ i, g (f i)=i)
include undoing

theorem liftStep (x : Config 16) :
    step (image f g) (lift f x)=(step table x).map (lift f) := by
  unfold step image lift
  simp only [undoing]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (table x.1).1 <;> rfl
  · simp only [ite_true]
    cases (table x.1).2 <;> rfl

theorem liftRun (x : Config 16) (t : ℕ) :
    run (image f g) (lift f x) t=(run table x t).map (lift f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add table,ih]
    cases run table x t with
    | none => rfl
    | some y => exact liftStep f g undoing y

theorem liftHalt (x : Config 16) (t : ℕ) :
    HaltAt (image f g) (lift f x) t ↔ HaltAt table x t := by
  rw [haltStep,haltStep,liftRun f g undoing,liftRun f g undoing,
    Option.map_eq_none_iff]
  simp only [ne_eq,Option.map_eq_none_iff]

end Relabel

def normalized : Machine 16 := image swap swap
def seed (xs : List ℕ) : Config 16 := (0,(input xs).2)
def infinite : Config 16 := (0,sparse.2)

theorem sequence (xs : List ℕ) (v : valid xs) :
    (∃ t, HaltAt normalized (seed xs) t) ↔ ∃ n∈xs, ¬Has n := by
  change (∃ t, HaltAt (image swap swap) (lift swap (input xs)) t) ↔ _
  simp only [liftHalt swap swap undo]
  rw [haltExists]
  exact finiteQueue v

theorem firstMiss (xs : List ℕ) (v : valid xs) (t : ℕ) (h : HaltAt normalized (seed xs) t) :
    ∃ ys n zs, xs=ys++n::zs ∧ clean ys ∧ ¬Has n ∧ ys.sum+10*ys.length+n+11≤t := by
  have d := (liftHalt swap swap undo (input xs) t).mp h
  obtain ⟨ys,n,zs,e,c,b,le⟩ := halted v ((haltStep _ _ _).mp d).2
  exact ⟨ys,n,zs,e,c,b,by omega⟩

theorem sparseIff : (∃ t, HaltAt normalized infinite t) ↔ ∃ n, Bad n := by
  change (∃ t, HaltAt (image swap swap) (lift swap sparse) t) ↔ _
  simp only [liftHalt swap swap undo]
  rw [haltExists]
  exact fullStream

theorem sparseBound {t : ℕ} (h : HaltAt normalized infinite t) :
    ∃ k, First k ∧ Bad (target k) ∧ (∀ n, Bad n → target k≤n) ∧
      k*k+15*k+15≤t ∧ target k<t := by
  have dead := (liftHalt swap swap undo sparse t).mp h
  obtain ⟨k,b,v,m,le⟩ := timed ((haltStep _ _ _).mp dead).2
  exact ⟨k,b,v,m,by omega,by unfold target;omega⟩

theorem encodedSpec :
    ((∃ t, HaltAt normalized infinite t) ↔ ∃ n, Bad n) ∧
      (∀ t, HaltAt normalized infinite t → ∃ n, Bad n ∧ n≤2*t+4) := by
  constructor
  · exact sparseIff
  intro t h
  obtain ⟨k,_,b,_,_,lt⟩ := sparseBound h
  exact ⟨_,b,by omega⟩

theorem driftBlank (t : ℕ) :
    Go table (t+4) (R 8 [] []) (R 1 (one t [false,false]) []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have st : Go table 1 (R 1 (one t [false,false]) [])
        (R 1 (one (t+1) [false,false]) []) := rfl
    exact ih.plus st

theorem blankDrift (t : ℕ) :
    run normalized (blank 0) (t+4)=some (lift swap (view (R 1 (one t [false,false]) []))) := by
  have e : blank (0:Fin 16) = lift swap (view (R 8 [] [])) := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => cases j <;> rfl
    | ofNat j => cases j <;> rfl
  rw [e,normalized,liftRun swap swap undo]
  exact congrArg (Option.map (lift swap)) (iterate_sound (driftBlank t))

theorem noBlankHalt (t : ℕ) : ¬HaltAt normalized (blank 0) t := by
  intro h
  have d := ((haltStep _ _ _).mp h).2
  have a := blankDrift t
  rw [show t+4=t+1+3 by omega,run_add,d] at a
  contradiction

theorem notBlank : ∀ i : ℕ, ∃ j : ℕ, i<j ∧ infinite.2 (j:ℤ)=true :=
  fun i => ⟨base (i+1),by have := baseLarge (i+1);omega,marked (i+1)⟩

end TM17.Three
#print axioms TM17.Three.sequence
#print axioms TM17.Three.firstMiss
#print axioms TM17.Three.sparseIff
#print axioms TM17.Three.sparseBound
#print axioms TM17.Three.encodedSpec
#print axioms TM17.Three.blankDrift
#print axioms TM17.Three.notBlank

#print axioms TM17.Three.noBlankHalt
