import OrbitSpec
/-! Interchange A and D to start at state zero. Renumbering adapted
from R91 PivotSpec, itself based on R85 NextSpec. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace TM17.Orbit
def switch (q : Fin 17) : Fin 17 := if q=0 then 3 else if q=3 then 0 else q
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

theorem sameTime (a u : ℕ) :
    run table0 (blank 0) a=run table0 (blank 0) u ↔
    run table (blank 3) a=run table (blank 3) u := by
  rw [show (blank 0 : Config 17)=lift (blank 3) from rfl,liftRun,liftRun]
  refine ⟨fun h => ?_,fun h => congrArg (Option.map lift) h⟩
  have e := congrArg (Option.map lift) h
  have b : ∀ x : Option (Config 17), (x.map lift).map lift=x := by
    rintro (_|⟨s,y⟩)
    · rfl
    change some (switch (switch s),y)=_
    rw [twice]
  rwa [b,b] at e

def atPair (p q : ℕ) : Config 17 :=
  (15,fun i : ℤ => decide ((1≤i ∧ i≤(p:ℤ)+1) ∨ ((p:ℤ)+3≤i ∧ i≤(p:ℤ)+q+3)))

theorem exactPair (p q : ℕ) : lift (input p q) = atPair p q := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  unfold atPair
  rw [decide_eq_true_eq]
  cases i with
  | negSucc j =>
    exact iff_of_false
      (by rw [show (lift (input p q)).2 (.negSucc j)=false from allZero_zero 1 allZero_nil j];decide)
      (by omega)
  | ofNat j =>
    cases j with
    | zero => exact iff_of_false (by change ¬false=true;decide) (by rw [show Int.ofNat 0=(0:ℤ) from rfl];omega)
    | succ j =>
      rw [show Int.ofNat (j+1)=((j:ℤ)+1) from rfl]
      change (one (p+1) (zero 1 (one (q+1) [])))[j]?.getD false=true ↔ _
      rw [read_rep,read_rep,read_rep]
      simp only [Bool.false_eq_true, List.getElem?_nil, Option.getD_none,
        and_false,or_false,false_or,and_true]
      omega

theorem transfer {p q t : ℕ} (g : run table (blank 3) t = some (input p q)) :
    run table0 (blank 0) t = some (atPair p q) := by
  rw [show (blank 0 : Config 17)=lift (blank 3) from rfl,liftRun,g,←exactPair]
  rfl

theorem completeRows (i : ℕ) (h : i<46) :
    let n := 6+2*i
    (A n).Prime ∧ (C n).Prime ∧ A n+C n=n ∧
      run table0 (blank 0) (clock i) = some (atPair (n-3) 3) ∧
      run table0 (blank 0) (clock i+scan n) = some (atPair (A n) (C n)) ∧
      run table0 (blank 0) (clock (i+1)) = some (atPair (n-1) 3) := by
  obtain ⟨a,b,c,d,e⟩ := valid i h
  refine ⟨a,b,c,transfer (reachesRow i h.le),transfer d,?_⟩
  unfold row at e
  rw [show 6+2*i+2-3=6+2*i-1 by omega] at e
  exact transfer e

theorem fromBlank :
    let v := run table0 (blank 0)
    (∀ s b, act table0 s b≠none) ∧
    v 153=some (atPair 3 3) ∧
    v 9791121=some (atPair 95 3) ∧
    v 11110309=some (atPair 89 9) ∧
    v 11517940=some (atPair 98 0) ∧
    v 11684744=some (atPair 97 1) ∧
    (∀ i, v (12209236+i) = some (lift (view (drift 97 i)))) ∧
    (∀ i j, i<j → v i ≠ v j) ∧
    (89:ℕ).Prime ∧ ¬(9:ℕ).Prime ∧ (79:ℕ).Prime ∧ (19:ℕ).Prime ∧ 79+19=98 := by
  refine ⟨by decide +kernel,transfer boot,transfer row98,transfer hit89,
    transfer rightZero,transfer rightOne,?_,?_,by decide,by decide,by decide,by decide,rfl⟩
  · intro i
    rw [show (blank 0 : Config 17)=lift (blank 3) from rfl,liftRun,finalRun]
    rfl
  exact fun _ _ h e => distinct h ((sameTime _ _).mp e)

end TM17.Orbit
#print axioms TM17.Orbit.exactPair
#print axioms TM17.Orbit.completeRows
#print axioms TM17.Orbit.fromBlank
