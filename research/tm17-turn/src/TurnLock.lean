import TurnDrift
/-! The first 176 steps determine the entire table, including directions.
Every input is exercised on a configuration for which the two directions
are distinguishable at a specified position, independent of the competing
write bit. Equality is taken on two-way tapes, including the state. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000
namespace TM17.Turn

def displacement (r : Bool) : ℤ := if r then 1 else -1
def patch (x : Config 17) (w : Bool) (i : ℤ) :=
  if i=0 then w else x.2 i
def result (x : Config 17) (a : Move 17) : Config 17 :=
  (a.2.2,fun j => patch x a.1 (j+displacement a.2.1))

theorem readStep (m : Machine 17) (x : Config 17) :
    step m x = (act m x.1 (x.2 0)).map (result x) := rfl

def separates (x : Config 17) (a : Move 17) (j : ℤ) :=
  let k := j+displacement (!a.2.1)
  k≠0 ∧ (result x a).2 j≠x.2 k

instance (x : Config 17) (a : Move 17) (j : ℤ) : Decidable (separates x a j) := by
  unfold separates
  infer_instance

theorem unique {x : Config 17} {a b : Move 17} {j : ℤ}
    (d : separates x a j) (h : result x a=result x b) : a=b := by
  obtain ⟨w,r,s⟩ := a
  obtain ⟨v,q,t⟩ := b
  have eq : r=q := by
    by_contra e
    have f : q=(!r) := by cases r <;> cases q <;> first | rfl | contradiction
    subst q
    apply d.2
    rw [h]
    exact ite_eq_right d.1
  subst q
  have state : s=t := congrArg Prod.fst h
  have val := congrArg (fun z : Config 17 => z.2 (-displacement r)) h
  simp only [result,patch,neg_add_cancel,ite_true] at val
  rw [state,val]

def witness : Fin 17 → (ℕ × ℤ) × (ℕ × ℤ)
  | 0 => ((2,0),(3,-1))
  | 1 => ((23,-2),(22,0))
  | 2 => ((0,1),(134,0))
  | 3 => ((5,0),(40,0))
  | 4 => ((1,0),(42,1))
  | 5 => ((175,0),(20,0))
  | 6 => ((56,-2),(25,1))
  | 7 => ((77,1),(26,0))
  | 8 => ((27,0),(18,0))
  | 9 => ((17,-1),(9,1))
  | 10 => ((62,-2),(4,0))
  | 11 => ((69,-2),(19,-1))
  | 12 => ((24,0),(21,-1))
  | 13 => ((163,0),(63,0))
  | 14 => ((6,1),(8,-2))
  | 15 => ((47,0),(43,0))
  | _ => ((11,0),(10,2))

def pick (s : Fin 17) (b : Bool) := if b then (witness s).2 else (witness s).1
def source (t : ℕ) := (iterate table (vacant 2) t).getD (vacant 2)
def move (s : Fin 17) (b : Bool) := (act table s b).getD (false,false,0)
def check (s : Fin 17) (b : Bool) : Prop :=
  let w := pick s b
  let x := source w.1
  w.1<176 ∧ iterate table (vacant 2) w.1=some x ∧
  x.s=s ∧ x.here=b ∧ act table s b=some (move s b) ∧
  separates (view x) (move s b) w.2
instance (s : Fin 17) (b : Bool) : Decidable (check s b) := by unfold check;infer_instance

theorem checked : ∀ s b, check s b := by decide +kernel

theorem forced (m : Machine 17)
    (h : ∀ t, t≤176 → run table (blank 2) t=run m (blank 2) t) :
    table=m := by
  have atCell (s : Fin 17) (b : Bool) : act table s b=act m s b := by
    obtain ⟨lt,it,hs,hb,actS,d⟩ := checked s b
    let t := (pick s b).1
    let x := source t
    have trace : run table (blank 2) t=some (view x) := by
      rw [←view_vacant]
      exact iterate_sound it
    have ht := h (t+1) lt
    rw [run_add,run_add m,←h t lt.le,trace,Option.bind_some,Option.bind_some] at ht
    change step table (view x)=step m (view x) at ht
    rw [readStep,readStep m,show (view x).1=s from hs,show (view x).2 0=b from hb,actS] at ht
    rw [actS]
    cases hh : act m s b with
    | none => rw [hh] at ht; contradiction
    | some u =>
      rw [hh,Option.map_some,Option.map_some,Option.some.injEq] at ht
      exact congrArg some (unique d ht)
  funext s
  exact Prod.ext (atCell s false) (atCell s true)

/-- Deleting F0 changes no observation through time 175. -/
def cut : Machine 17 := fun s => if s=5 then (none,(table s).2) else table s

theorem until175 : ∀ t : Fin 176,
    iterate table (vacant 2) t.val=some (source t.val) ∧
    iterate cut (vacant 2) t.val=some (source t.val) := by decide +kernel

theorem sharp :
    (∀ t, t≤175 → run table (blank 2) t=run cut (blank 2) t) ∧
    (∃ x, run cut (blank 2) 175=some x ∧ step cut x=none) := by
  constructor
  · intro t h
    obtain ⟨u,v⟩ := until175 ⟨t,by omega⟩
    rw [←view_vacant]
    exact (iterate_sound u).trans (iterate_sound v).symm
  · refine ⟨view (source 175),?_,?_⟩
    · rw [←view_vacant]
      exact iterate_sound (until175 175).2
    · rfl

end TM17.Turn
#print axioms TM17.Turn.checked
#print axioms TM17.Turn.forced
#print axioms TM17.Turn.sharp
