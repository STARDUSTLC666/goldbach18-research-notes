import TrioBoot
/-! A literal undefined action, initial state 0, and a time bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Trio

def switch (q : Fin 17) : Fin 17 := if q=0 then 8 else if q=8 then 0 else q
def lift (x : Config 17) : Config 17 := (switch x.1,x.2)
def change (a : Move 17) : Move 17 := (a.1,a.2.1,switch a.2.2)
def table0 : Machine 17 := fun s =>
  ((table (switch s)).1.map change,(table (switch s)).2.map change)

theorem twice : ∀ s : Fin 17, switch (switch s)=s := by decide

theorem liftStep (x : Config 17) :
    step table0 (lift x)=(step table x).map lift := by
  unfold step table0 lift
  simp only [twice]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (table x.1).1 <;> rfl
  · simp only [ite_true]
    cases (table x.1).2 <;> rfl

theorem liftRun (x : Config 17) (t : ℕ) :
    run table0 (lift x) t=(run table x t).map lift := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add table,ih]
    cases run table x t with
    | none => rfl
    | some y => exact liftStep y

def Stop (w : ℤ → Bool) (t : ℕ) :=
  ∃ c, run table0 (0,w) t=some c ∧ step table0 c=none

theorem halting (w : ℤ → Bool) : (∃ t, Stop w t) ↔ Dies (8,w) := by
  have f (t : ℕ) : run table0 (0,w) t=(run table (8,w) t).map lift :=
    liftRun (8,w) t
  constructor
  · rintro ⟨t,c,g,h⟩
    have z : run table0 (0,w) (t+1)=none := by rw [run_add,g];exact h
    rw [f] at z
    exact ⟨_,Option.map_eq_none_iff.mp z⟩
  rintro ⟨u,bad⟩
  have z : run table0 (0,w) u=none := by rw [f,bad];rfl
  clear bad
  induction u with
  | zero => contradiction
  | succ u ih =>
    cases g : run table0 (0,w) u with
    | none => exact ih g
    | some c =>
      rw [run_add,g] at z
      exact ⟨u,c,g,z⟩

theorem lower {w : ℤ → Bool} {u t : ℕ} {c : Config 17}
    (live : run table (8,w) u=some c) (h : Stop w t) : u≤t := by
  obtain ⟨z,f,g⟩ := h
  by_contra! lt
  have eq : run table0 (0,w) u=some (lift c) := by
    rw [show ((0,w) : Config 17)=lift (8,w) from rfl,liftRun,live];rfl
  have z0 : run table0 (0,w) (t+1)=none := by rw [run_add,f];exact g
  rw [show u=t+1+(u-t-1) by omega,run_add,z0] at eq
  contradiction

theorem singleStop (n : ℕ) (hn : 4≤n) (even : n%2=0) :
    (∃ t, Stop (single n) t) ↔ (n-1).Prime ∨ ¬Has n :=
  (halting _).trans (singleIff n hn even)

def Valid (w : ℤ → Bool) (n : ℕ) :=
  ((∃ t, Stop w t) ↔ ¬Has n) ∧ (∀ t, Stop w t → n≤t)

theorem uniform (n : ℕ) (hn : 4≤n) (even : n%2=0) :
    Valid (three n) n :=
  ⟨(halting _).trans (threeIff n hn even),fun _ => lower (launch n hn)⟩

theorem compressed (n : ℕ) (hn : 4≤n) (even : n%2=0) :
    Valid (adaptive n) n := by
  refine ⟨(halting _).trans (adaptiveIff n hn even),?_⟩
  intro t h
  unfold adaptive at h
  split at h
  · exact lower (launch n hn) h
  · have := lower (tiny n hn) h
    omega

theorem blank0 : ¬∃ t, Stop (fun _ => false) t := by
  rw [halting]
  rintro ⟨t,h⟩
  exact realBlank t h

theorem singleFailure :
    (Has 4 ∧ ∃ t, Stop (single 4) t) := by
  exact ⟨⟨2,2,by decide,by decide,rfl⟩,
    (singleStop 4 (by decide) (by decide)).mpr (.inl (by decide))⟩
end TM17.Trio
#print axioms TM17.Trio.uniform
#print axioms TM17.Trio.compressed
#print axioms TM17.Trio.singleStop
#print axioms TM17.Trio.blank0
