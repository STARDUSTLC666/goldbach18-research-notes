import WakeBoot
/-! A mark following two or more completed cycles can trigger the
existing 3+3 merge, or the undefined Q1 rule one cell later. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
namespace TM17.Wake

def seed (n : ℕ) : Config 17 := (3,fun i : ℤ => decide (i=(n:ℤ)))
theorem oneMark (n : ℕ) {r : Bits} (hr : AllZero r) :
    view (post [] (zero n (true::r)))=seed (n+1) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [seed,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change ([false])[j]?.getD false=true ↔ _
    rw [allZero_cons allZero_nil]
    simp
    omega
  | ofNat j => cases j with
    | zero =>
      change false=true ↔ _
      simp
      omega
    | succ j =>
      change (zero n (true::r))[j]?.getD false=true ↔ _
      have d (a : ℕ) : (true::r)[a]?.getD false=true ↔ a=0 := by
        cases a with
        | zero => simp
        | succ b =>
          change r[b]?.getD false=true ↔ _
          rw [hr]
          simp
      rw [read_rep,d]
      simp
      omega

theorem trigger (k : ℕ) {r : Bits} (hr : AllZero r) :
    run machine (seed (5*k+11)) (45*(k+2))=
      some (view (up (Twig.accepted 3 3 (memory k []) r))) := by
  rw [show 5*k+11=5*(k+2)+1 by omega,←oneMark _ (allZero_cons hr)]
  exact iterate_sound (iterateCycle (k+2) [] (true::false::r))

def stopState (k : ℕ) :=
  R (k:=17) 16 (false::true::false::memory k []) [true]

theorem halt (k : ℕ) :
    run machine (seed (5*k+2)) (45*k+2)=some (view (stopState k)) ∧
    step machine (view (stopState k))=none ∧
    run machine (seed (5*k+2)) (45*k+3)=none := by
  have a := iterateCycle k [] [false,true]
  have b : Go machine 2 (post (memory k []) [false,true]) (stopState k) := rfl
  have g := iterate_sound (a.plus b)
  rw [show zero (5*k) [false,true]=zero (5*k+1) [true] by exact rep_push _ _ _,
      oneMark _ allZero_nil] at g
  refine ⟨g,rfl,?_⟩
  rw [show 45*k+3=45*k+2+1 by omega,run_add,g]
  rfl

theorem start8 (k : ℕ) {r : Bits} (hr : AllZero r) :
    run machine (seed (5*k+11)) (45*k+161)=
      some (view (up (Twig.point 5 3 (memory k []) r))) := by
  obtain ⟨x,lo,hi,_,_,g⟩ :=
    Twig.restore 3 (q:=3) (by decide) (by decide) (memory k [])
  rw [show x=1 by omega] at g
  have h : Go Twig.machine 71 (Twig.accepted 3 3 (memory k []) (Twig.more r))
      (Twig.point 5 3 (memory k []) r) :=
    ((Twig.reload 3 (q:=3) (by decide) (memory k []) r).plus (g r)).time (by decide +kernel)
  rw [show 45*k+161=45*(k+2)+71 by omega,run_add,trigger k (allZero_zero 2 hr)]
  exact iterate_sound (sim h)

theorem ok : Twig.check 113 5 3=true := by decide +kernel

theorem rows (k : ℕ) :
    ∃ u v, 45*k+161≤u ∧ u<v ∧
      run machine (seed (5*k+11)) u=some (view (up (Twig.point 89 9 (memory k []) [false,false]))) ∧
      run machine (seed (5*k+11)) v=some (view (up (Twig.finalState (memory k [])))) := by
  obtain ⟨d,i,a⟩ := Twig.follow ok (memory k [])
  obtain ⟨j,hj,b⟩ := Twig.end98 (memory k [])
  have s := start8 k (allZero_zero d (allZero_zero 2 allZero_nil))
  have g : run machine (seed (5*k+11)) (45*k+161+i)=
      some (view (up (Twig.point 89 9 (memory k []) [false,false]))) := by
    rw [run_add,s]
    exact iterate_sound (sim a)
  refine ⟨45*k+161+i,45*k+161+i+j,by omega,by omega,g,?_⟩
  rw [run_add,g]
  exact iterate_sound (sim b)

end TM17.Wake
#print axioms TM17.Wake.trigger
#print axioms TM17.Wake.halt
#print axioms TM17.Wake.start8
#print axioms TM17.Wake.rows
