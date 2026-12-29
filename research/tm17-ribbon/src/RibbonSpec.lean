import RibbonStream
/-! Relabel C as 0 and optionally pad to Fin 17. All statements here
refer to explicitly encoded initial tapes except blankHalt.
No result on the encoded tapes is a solution of the blank-tape task. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Ribbon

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

def swap (s : Fin 14) := if s=0 then (2:Fin 14) else if s=2 then 0 else s
def pad (s : Fin 14) : Fin 17 := (swap s).castSucc.castSucc.castSucc
def readPad (s : Fin 17) := swap (⟨s.val%14,by omega⟩ : Fin 14)
theorem undo : ∀ s, swap (swap s)=s := by decide
theorem undoPad : ∀ s, readPad (pad s)=s := by decide

section Relabel
variable {d : ℕ} (f : Fin 14 → Fin d) (g : Fin d → Fin 14)

def change (a : Move 14) : Move d := (a.1,a.2.1,f a.2.2)
def lift (x : Config 14) : Config d := (f x.1,x.2)
def image : Machine d := fun s =>
  ((table (g s)).1.map (change f),(table (g s)).2.map (change f))

variable (undoing : ∀ i, g (f i)=i)
include undoing

theorem liftStep (x : Config 14) :
    step (image f g) (lift f x)=(step table x).map (lift f) := by
  unfold step image lift
  simp only [undoing]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (table x.1).1 <;> rfl
  · simp only [ite_true]
    cases (table x.1).2 <;> rfl

theorem liftRun (x : Config 14) (t : ℕ) :
    run (image f g) (lift f x) t=(run table x t).map (lift f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add table,ih]
    cases run table x t with
    | none => rfl
    | some y => exact liftStep f g undoing y

theorem liftHalt (x : Config 14) (t : ℕ) :
    HaltAt (image f g) (lift f x) t ↔ HaltAt table x t := by
  rw [haltStep,haltStep,liftRun f g undoing,liftRun f g undoing,
    Option.map_eq_none_iff]
  simp only [ne_eq,Option.map_eq_none_iff]

end Relabel

def normalized : Machine 14 := image swap swap
def padded : Machine 17 := image pad readPad
def seed (xs : List ℕ) : Config 14 := (0,(input xs).2)
def infinite : Config 14 := (0,sparse.2)
def stream17 : Config 17 := (0,sparse.2)

theorem sequence (xs : List ℕ) (v : valid xs) :
    (∃ t, HaltAt normalized (seed xs) t) ↔ ∃ n∈xs, ¬Has n := by
  change (∃ t, HaltAt (image swap swap) (lift swap (input xs)) t) ↔ _
  simp only [liftHalt swap swap undo]
  rw [haltExists]
  exact finiteQueue v

theorem firstMiss (xs : List ℕ) (v : valid xs) (t : ℕ) (h : HaltAt normalized (seed xs) t) :
    ∃ ys n zs, xs=ys++n::zs ∧ clean ys ∧ ¬Has n ∧ ys.sum+n+6≤t := by
  have d := (liftHalt swap swap undo (input xs) t).mp h
  obtain ⟨ys,n,zs,e,c,b,le⟩ := halted v ((haltStep _ _ _).mp d).2
  exact ⟨ys,n,zs,e,c,b,by omega⟩

theorem same (t : ℕ) : HaltAt padded stream17 t ↔ HaltAt normalized infinite t :=
  (liftHalt pad readPad undoPad sparse t).trans (liftHalt swap swap undo sparse t).symm

theorem sparseIff : (∃ t, HaltAt normalized infinite t) ↔ ∃ n, Bad n := by
  change (∃ t, HaltAt (image swap swap) (lift swap sparse) t) ↔ _
  simp only [liftHalt swap swap undo]
  rw [haltExists]
  exact fullStream

theorem sparseBound {t : ℕ} (h : HaltAt normalized infinite t) :
    ∃ k, First k ∧ Bad (target k) ∧ (∀ n, Bad n → target k≤n) ∧
      k*k+5*k+10≤t ∧ target k<t := by
  have dead := (liftHalt swap swap undo sparse t).mp h
  obtain ⟨k,b,v,m,le⟩ := timed ((haltStep _ _ _).mp dead).2
  exact ⟨k,b,v,m,by omega,by unfold target;omega⟩

theorem encodedSpec :
    ((∃ t, HaltAt padded stream17 t) ↔ ∃ n, Bad n) ∧
      (∀ t, HaltAt padded stream17 t → ∃ n, Bad n ∧ n≤2*t+4) := by
  constructor
  · simp only [same];exact sparseIff
  intro t h
  obtain ⟨k,_,b,_,_,lt⟩ := sparseBound ((same t).mp h)
  exact ⟨_,b,by omega⟩

theorem blankHalt : HaltAt normalized (blank 0) 0 := ⟨_,rfl,rfl⟩

theorem missedClock :
    ¬(∀ t, HaltAt padded (blank 0) t → ∃ n, Bad n ∧ n≤2*t+4) := by
  intro claim
  obtain ⟨n,⟨h,_,bad⟩,le⟩ := claim 0 ⟨_,rfl,rfl⟩
  exact bad 2 2 Nat.prime_two Nat.prime_two (by omega)

theorem notBlank : ∀ i : ℕ, ∃ j : ℕ, i<j ∧ stream17.2 (j:ℤ)=true :=
  fun i => ⟨base i+1,by have := baseLarge i;omega,marked i⟩

end TM17.Ribbon
#print axioms TM17.Ribbon.sequence
#print axioms TM17.Ribbon.firstMiss
#print axioms TM17.Ribbon.sparseIff
#print axioms TM17.Ribbon.sparseBound
#print axioms TM17.Ribbon.encodedSpec
#print axioms TM17.Ribbon.blankHalt
#print axioms TM17.Ribbon.notBlank

#print axioms TM17.Ribbon.missedClock
