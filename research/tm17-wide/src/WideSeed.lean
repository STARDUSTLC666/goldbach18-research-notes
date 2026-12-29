import WideBlank
/-! Four marks and no infinite tail suffice for an unbounded sequence
of right rejections on even arguments. The tested sums are odd.
A permutation sends the original G start to state zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
namespace TM17.Wide
open Cap (entry payload)

def seed : Tape 17 := R 6 (zero 8 (one 1 (zero 3 []))) (zero 4 (one 3 (zero 2 [])))
def marks (i : ℤ) := decide (i= -9 ∨ (4≤i ∧ i≤6))

theorem bits : view seed=(6,marks) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [marks,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (zero 8 (one 1 (zero 3 [])))[j]?.getD false=true ↔ _
    simp only [zero,one,read_rep,allZero_nil _]
    simp
    omega
  | ofNat j =>
    cases j with
    | zero => exact iff_of_false (by decide) (by decide)
    | succ j =>
      rw [show Int.ofNat (j+1)=(j:ℤ)+1 from rfl]
      change (zero 3 (one 3 (zero 2 [])))[j]?.getD false=true ↔ _
      simp [zero,one,read_rep]
      omega

theorem boot : run machine (6,marks) 96=some (pair 9 6) := by
  have g : Go machine 96 seed (entry 9 8 [false] (payload 0 4 [false])) := rfl
  have h := iterate_sound g
  have clean : view (entry 9 8 [false] (payload 0 4 [false]))=pair 9 6 :=
    padded (by decide : 2≤9) 6 (allZero_cons allZero_nil) (allZero_cons allZero_nil)
  rwa [bits,clean] at h

theorem enter : ∃ t, 96<t ∧ run machine (6,marks) t=some (pair 11 6) := by
  obtain ⟨u,hu,g⟩ := (rise (by decide : 2≤9) (by decide) 6).trans
    (rise (by decide : 2≤10) (by decide) 6)
  exact ⟨96+u,by omega,by rw [run_add,boot];exact g⟩

def switch (q : Fin 17) : Fin 17 := if q=0 then 6 else if q=6 then 0 else q
def lift (x : Config 17) : Config 17 := (switch x.1,x.2)
def change (a : Move 17) : Move 17 := (a.1,a.2.1,switch a.2.2)
def machine0 : Machine 17 := fun s =>
  ((machine (switch s)).1.map change,(machine (switch s)).2.map change)

theorem twice : ∀ s : Fin 17, switch (switch s)=s := by decide

theorem liftStep (x : Config 17) :
    step machine0 (lift x)=(step machine x).map lift := by
  unfold step machine0 lift
  simp only [twice]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (machine x.1).1 <;> rfl
  · simp only [ite_true]
    cases (machine x.1).2 <;> rfl

theorem liftRun (x : Config 17) (t : ℕ) :
    run machine0 (lift x) t=(run machine x t).map lift := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add machine,ih]
    cases run machine x t with
    | none => rfl
    | some y => exact liftStep y

theorem unbounded (k : ℕ) :
    ∃ t, 96+k<t ∧ run machine0 (0,marks) t=some (lift (pair 11 (6+2*k))) := by
  obtain ⟨u,hu,g⟩ := enter
  have st : Stable 11 := ⟨by decide,by decide,by decide⟩
  obtain ⟨v,hv,f⟩ := evenRun st (by decide : 4≤6) (by decide) k
  refine ⟨u+v,by omega,?_⟩
  rw [show ((0,marks) : Config 17)=lift (6,marks) from rfl,liftRun,run_add,g,Option.bind_some,f]
  rfl

theorem noRepeat : Distinct machine0 (0,marks) := by
  obtain ⟨u,_,g⟩ := enter
  have st : Stable 11 := ⟨by decide,by decide,by decide⟩
  have h := earlier g (distinct st (by decide))
  intro i j lt eq
  rw [show ((0,marks) : Config 17)=lift (6,marks) from rfl,liftRun,liftRun] at eq
  have e := congrArg (Option.map lift) eq
  have b : ∀ x : Option (Config 17), (x.map lift).map lift=x := by
    rintro (_|⟨s,y⟩)
    · rfl
    change some (switch (switch s),y)=_
    rw [twice]
  rw [b,b] at e
  exact h i j lt e

theorem realBlank (t : ℕ) : run machine0 (blank 0) t≠none := by
  rw [show (blank 0 : Config 17)=lift (blank 6) from rfl,liftRun]
  have h := blankLive 6 (by decide) (by decide) (by decide) t
  simpa using h

end TM17.Wide
#print axioms TM17.Wide.bits
#print axioms TM17.Wide.boot
#print axioms TM17.Wide.unbounded
#print axioms TM17.Wide.noRepeat
#print axioms TM17.Wide.realBlank
