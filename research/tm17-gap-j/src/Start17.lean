import Target17
/-! A swap of labels makes any of the 17 states the new public start.
The public time convention is preserved in both directions. -/
set_option autoImplicit false
namespace TM17.Label

def swap (s i : Fin 17) := if i=0 then s else if i=s then 0 else i

theorem flip (s i : Fin 17) : swap s (swap s i) = i := by
  unfold swap
  split_ifs <;> simp_all

def enc (s : Fin 17) (x : Config 17) : Config 17 := (swap s x.1,x.2)
def change (s : Fin 17) (m : Move 17) : Move 17 := (m.1,m.2.1,swap s m.2.2)
def number (M : Machine 17) (s : Fin 17) : Machine 17 := fun i =>
  let row := M (swap s i)
  (row.1.map (change s),row.2.map (change s))

theorem unc (s : Fin 17) (x : Config 17) : enc s (enc s x) = x := by
  simp [enc,flip]

theorem plainStep (M : Machine 17) (s : Fin 17) (x : Config 17) :
    step (number M s) (enc s x)=(step M x).map (enc s) := by
  unfold step enc number
  dsimp only
  rw [flip]
  cases h : x.2 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true,Option.map_map] <;> rfl

theorem trace (M : Machine 17) (s : Fin 17) (t : ℕ) :
    run (number M s) (blank 0) t=(run M (blank s) t).map (enc s) := by
  induction t with
  | zero => simp [run,blank,enc,swap]; exact Eq.symm
  | succ t ih =>
    change (run (number M s) (blank 0) t).bind (step (number M s))=
      ((run M (blank s) t).bind (step M)).map (enc s)
    rw [ih]
    cases run M (blank s) t with
    | none => rfl
    | some y => exact plainStep M s y

theorem halted (M : Machine 17) (s : Fin 17) (t : ℕ) :
    Rows.HaltAt (number M s) (blank 0) t ↔ Rows.HaltAt M (blank s) t := by
  unfold Rows.HaltAt
  rw [trace]
  constructor
  · rintro ⟨c,h,a⟩
    obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [plainStep,Option.map_eq_none_iff] at a
    exact ⟨_,e,a⟩
  rintro ⟨c,h,a⟩
  exact ⟨enc s c,by rw [h];rfl,by rw [plainStep,a];rfl⟩

theorem numbered (M : Machine 17) (s : Fin 17) :
    Rows.BlankSpec (number M s) 0 ↔ Rows.BlankSpec M s := by
  simp only [Rows.BlankSpec,halted]

def EveryEven : Prop := ∀ n, 4≤n → n%2=0 → Rows.Has n

theorem liveIff {k : ℕ} {N : Machine k} {a : Fin k}
    (live : ∀ t, ∃ c, run N (blank a) t=some c) :
    Rows.BlankSpec N a ↔ EveryEven := by
  have noneAt (t : ℕ) : ¬Rows.HaltAt N (blank a) t := by
    rintro ⟨c,h,g⟩
    obtain ⟨_,e⟩ := live (t+1)
    change (run N (blank a) t).bind (step N)=some _ at e
    rw [h,Option.bind_some,g] at e
    contradiction
  constructor
  · intro spec n lo ev
    by_contra bad
    obtain ⟨t,h⟩ := spec.1.mpr ⟨n,(Rows.badIff n).mpr ⟨lo,ev,bad⟩⟩
    exact noneAt t h
  intro gc
  refine ⟨⟨?_,?_⟩,fun t h => (noneAt t h).elim⟩
  · rintro ⟨t,h⟩
    exact (noneAt t h).elim
  rintro ⟨n,h⟩
  obtain ⟨lo,ev,bad⟩ := (Rows.badIff n).mp h
  exact (bad (gc n lo ev)).elim

end TM17.Label
#print axioms TM17.Label.trace
#print axioms TM17.Label.halted
#print axioms TM17.Label.numbered
#print axioms TM17.Label.liveIff
