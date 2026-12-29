import OrbitCheckSound
import OrbitSpec
/-! The two obstruction tests occur on the same orbit. Positive
witnesses for the neighboring thresholds use the same two gates. -/
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 12000
namespace TM17.OrbitCheck
variable {m : Machine 17} {n t : ℕ} {x : Cell}

theorem realGates :
    run Orbit.table (blank 3) 874 = some (Orbit.input 9 3) ∧
    run Orbit.table (blank 3) (874+Orbit.leftCost 9) = some (view left9) ∧
    run Orbit.table (blank 3) 11110309 = some (Orbit.input 89 9) ∧
    run Orbit.table (blank 3) (11110309+Orbit.bothCost 89 9) = some (view right9) := by
  have e : run Orbit.table (blank 3) 874 = some (Orbit.input 9 3) := by
    rw [←show Orbit.clock 3=874 by decide +kernel]
    exact Orbit.reachesRow 3 (by decide)
  have g : Split.mark 9=2 := by decide +kernel
  refine ⟨e,?_,Orbit.hit89,?_⟩
  · have a := Orbit.left (p:=9) (by decide) [] (one 4 [])
    rw [g] at a
    rw [run_add,e,Option.bind_some]
    exact iterate_sound a
  · have a := Orbit.right (p:=89) (q:=9) (by decide) (by decide) []
    rw [g] at a
    rw [run_add,Orbit.hit89,Option.bind_some]
    exact iterate_sound a

def certify (m : Machine 17) (n : ℕ) : ℕ → Cell → Bool
  | 0,x => pos x==2 && suff n x.right
  | t+1,x => if pos x=2 then false else
    match act m x.s x.here with
    | none => false
    | some u => certify m n t (moveTape x u)

theorem longEnough {l : Bits} (h : suff n l=true) :
    ∀ j : ℕ, j<n → l[j]?.getD false=true := by
  induction n generalizing l with
  | zero => intro j e;omega
  | succ n ih =>
    cases l with
    | nil => contradiction
    | cons b l =>
      rw [suff,Bool.and_eq_true] at h
      intro j e
      cases j with
      | zero => exact h.1
      | succ j => exact ih h.2 j (by omega)

theorem certified (h : certify m n t x=true) : First m n t (view x) := by
  induction t generalizing x with
  | zero =>
    rw [certify,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨⟨_,rfl,seen.mpr h.1,longEnough h.2⟩,by intro i hi;omega⟩
  | succ t ih =>
    rw [certify] at h
    split at h
    · contradiction
    rename_i ne
    cases a : act m x.s x.here with
    | none => rw [a] at h; contradiction
    | some u =>
      rw [a] at h
      obtain ⟨⟨y,r,hit,s⟩,f⟩ := ih (x:=moveTape x u) h
      refine ⟨⟨y,by rw [oneMore,a,Option.bind_some,r],hit,s⟩,?_⟩
      intro i hi z e
      cases i with
      | zero =>
        change some (view x)=some z at e
        cases e
        exact fun g => ne (seen.mp g)
      | succ i =>
        rw [oneMore,a,Option.bind_some] at e
        exact f i (by omega) z e

def edit (u v w : Action) : Machine 17 :=
  fun s => if s=3 then ((Orbit.table s).1,some u) else
    if s=4 then (some v,some w) else Orbit.table s

theorem editable (u v w : Action) : LocalEdit (edit u v w) := by
  intro s b h
  by_cases a : s=3
  · have d : b=false := by cases b; rfl;exact (h (Or.inl ⟨a,rfl⟩)).elim
    subst s;subst b;rfl
  · have f : s≠4 := fun hs => h (Or.inr hs)
    simp only [act,edit,ite_eq_right a,ite_eq_right f]

def six := edit (false,true,4) (true,true,3) (true,false,4)
def twelve := edit (true,false,4) (true,false,2) (true,false,3)

theorem atSix : LocalEdit six ∧ First six 6 88 (view left9) ∧ First six 6 573 (view right9) :=
  ⟨editable _ _ _, certified (by decide +kernel), certified (by decide +kernel)⟩

theorem atTwelve : LocalEdit twelve ∧ First twelve 4 28 (view left9) ∧
    First twelve 12 193 (view right9) :=
  ⟨editable _ _ _, certified (by decide +kernel), certified (by decide +kernel)⟩

theorem weaken {v : ℕ} {c : Config 17} (g : First m n t c) (le : v≤n) : First m v t c := by
  obtain ⟨⟨y,r,b,f⟩,e⟩ := g
  exact ⟨⟨y,r,b,fun j h => f j (by omega)⟩,e⟩

end TM17.OrbitCheck
#print axioms TM17.OrbitCheck.realGates
#print axioms TM17.OrbitCheck.atSix
#print axioms TM17.OrbitCheck.atTwelve
