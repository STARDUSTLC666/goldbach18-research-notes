import FoldFront
/-! Every nonempty deletion, allowing simultaneous removals.
The bound is exact, with D1 the last slot visited for the first time. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
namespace TM17.Fold.Data

def witness (a : Fin 17) (b : Bool) : ℕ :=
  (0x200500c01c0f00312610c2601609212821001014020240190301440b83c13e12c0880b8000080901409a0540d000 >>>
    (11*(2*a.val + if b then 1 else 0)))%2048

theorem visited : ∀ a : Fin 17, ∀ b : Bool,
    witness a b ≤ 1024 ∧ q (witness a b)=a ∧ rd (witness a b)=b := by decide +kernel

def Deletion (M : Machine 17) :=
  ∀ a b, act M a b=none ∨ act M a b=act program a b

variable {M : Machine 17}

theorem beforeHole (d : Deletion M) {t : ℕ} (h : t≤1024)
    (live : ∀ i, i<t → act M (q i) (rd i) ≠ none) :
    run M (blank 0) t=some (q t,memory t) := by
  induction t with
  | zero =>
    rw [initial,show q 0=0 by decide +kernel]
    rfl
  | succ t ih =>
    change (run M (blank 0) t).bind (step M)=_
    rw [ih (by omega) (fun _ lt => live _ (by omega)),Option.bind_some]
    apply withStep (by omega)
    rw [(d _ _).resolve_left (live t (by omega))]
    exact (checked (by omega)).1

theorem atHole (d : Deletion M) {t : ℕ} (h : t≤1024)
    (live : ∀ i, i<t → act M (q i) (rd i) ≠ none)
    (stop : act M (q t) (rd t)=none) : Rows.HaltAt M (blank 0) t := by
  refine ⟨_,beforeHole d h live,?_⟩
  apply Option.map_eq_none_iff.mpr
  change act M (q t) (memory t 0)=none
  rwa [input (by omega)]

theorem deletionStops (d : Deletion M) (hole : ∃ a b, act M a b=none) :
    ∃ t, t≤1024 ∧ Rows.HaltAt M (blank 0) t := by
  obtain ⟨a,b,e⟩ := hole
  obtain ⟨l,f,g⟩ := visited a b
  have has : ∃ i, i≤1024 ∧ act M (q i) (rd i)=none :=
    ⟨_,l,by rwa [f,g]⟩
  obtain ⟨h,stop⟩ := Nat.find_spec has
  refine ⟨_,h,atHole d h ?_ stop⟩
  exact fun i lt x => Nat.find_min has lt ⟨by omega,x⟩

theorem deletionFails (d : Deletion M) (hole : ∃ a b, act M a b=none) :
    ¬Rows.BlankSpec M 0 := by
  intro ok
  obtain ⟨t,l,h⟩ := deletionStops d hole
  have := noEarlyHalt ok h
  omega

def cutD : Machine 17 := fun a =>
  ((program a).1,if a=3 then none else (program a).2)

theorem sharp : Deletion cutD ∧ Rows.HaltAt cutD (blank 0) 1024 := by
  have d : Deletion cutD := by unfold Deletion; decide +kernel
  have early : ∀ i : Fin 1024, ¬(q i.val=3 ∧ rd i.val=true) := by decide +kernel
  refine ⟨d,atHole d le_rfl ?_ (by decide +kernel)⟩
  intro i lt h
  have g := total (q i) (rd i)
  unfold act cutD at h
  unfold act at g
  cases b : rd i <;> rw [b] at h g
  · simp_all only [Bool.false_eq_true,ite_false,Option.isSome_none]
  have ne : q i ≠ 3 := fun e => early ⟨i,lt⟩ ⟨e,b⟩
  simp only [ite_true,ne,ite_false] at h g
  rw [h] at g
  contradiction

end TM17.Fold.Data
#print axioms TM17.Fold.Data.deletionStops
#print axioms TM17.Fold.Data.deletionFails
#print axioms TM17.Fold.Data.sharp
