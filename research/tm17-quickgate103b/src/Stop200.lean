import Exclude201
import End200
import PatchSieve
/-! The extremum at 200 is always a false halt. Even allowing arbitrary
next writes and directions, any partial table stops at exactly that time. -/
set_option autoImplicit false
namespace QuickCut
open ZeroStart QuickStream QuickStream.Deletion

theorem forced200 (m : Machine 16) (s : Fin 16)
    (h : follows m (seed s) 16 200=true) (hole : ∃ q b, m q b=none) :
    Stops (tick m) (seed s) 200 := by
  obtain ⟨q,y,_,a,r,b,c⟩ := terminal m 200 16 (seed s) h bits201
  change y.state=q 216 at r
  change front y.fore=false at b
  have missing : m (q 216) false=none := by
    by_contra miss
    exact exclude (q:=q) (m:=m) c (by cases e : m (q 216) false with
      | none => exact (miss e).elim
      | some => rfl) hole
  refine ⟨y,a,?_⟩
  rw [tick,r,b,missing];rfl
abbrev R := Rules (Fin 16)
def packaged (p : R) : Program16 := fun q => (p q false,p q true)

theorem frameStep (p : R) (z : QZ) :
    step (packaged p) (frame z) = (tick p z).map frame := by
  rcases z with ⟨q,l,r⟩
  have c : cells l r 0 = front r := List.headD_eq_getD.symm
  have e : read (packaged p) q (front r) = p q (front r) := by cases front r <;> rfl
  simp only [step,frame,c,tick,e]
  cases p q (front r) with
  | none => rfl
  | some a =>
    obtain ⟨w,d,k⟩ := a
    cases d
    · apply congrArg some
      exact Prod.ext rfl (funext (fun i => (move_l l r w i).symm))
    · apply congrArg some
      exact Prod.ext rfl (funext (fun i => (move_r l r w i).symm))

theorem carry (p : R) (z : QZ) (t : ℕ) :
    iter (step (packaged p)) (frame z) t = (iter (tick p) z t).map frame := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter _ _ t).bind _ = ((iter _ _ t).bind _).map _
    rw [ih]
    cases iter (tick p) z t with
    | none => rfl
    | some q => exact frameStep p q


theorem whole200 (m : Machine 16) (s : Fin 16)
    (h : follows m (seed s) 16 200=true) (hole : ∃ q b, m q b=none) :
    Stops (step (packaged m)) (s,fun _ => false) 200 := by
  obtain ⟨y,g,v⟩ := forced200 m s h hole
  have e : (s,fun _ : Int => false)=frame (seed s) := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> simp [seed,frame,cells]
  rw [e]
  exact ⟨_,by rw [carry,g];rfl,by rw [frameStep,v];rfl⟩

theorem invalid (m : Machine 16) (s : Fin 16)
    (h : follows m (seed s) 16 200=true) (hole : ∃ q b, m q b=none) :
    ¬ (∀ t, Stops (step (packaged m)) (s,fun _ => false) t →
          ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  intro bound
  obtain ⟨n,b,l⟩ := bound 200 (whole200 m s h hole)
  have := QuickStream.Patch.lower b
  omega

def works (m : Machine 16) (s : Fin 16) : Prop :=
  let stops := Stops (step (packaged m)) (s,fun _ => false)
  ((∃ t, stops t) ↔ ∃ n, BadEven n) ∧
  (∀ t, stops t → ∃ n, BadEven n ∧ n ≤ 2*t+4)

theorem exactCriterion (m : Machine 16) (s : Fin 16) (h : follows m (seed s) 16 200=true) :
    works m s ↔ (∀ q b, m q b ≠ none) ∧ (∀ n, ¬BadEven n) := by
  have nonhalt : (∀ q b, m q b ≠ none) →
      ∀ t, ¬ Stops (step (packaged m)) (s,fun _ => false) t := by
    rintro full t ⟨y,_,e⟩
    have a : read (packaged m) y.1 (y.2 0) = m y.1 (y.2 0) := by
      cases y.2 0 <;> rfl
    exact full y.1 (y.2 0) (by simpa [step,a] using e)
  constructor
  · intro ok
    have f : ∀ q b, m q b ≠ none :=
      fun q b miss => invalid m s h ⟨q,b,miss⟩ ok.2
    refine ⟨f,?_⟩
    intro n g
    obtain ⟨t,d⟩ := ok.1.mpr ⟨n,g⟩
    exact nonhalt f t d
  · rintro ⟨full,all⟩
    exact ⟨⟨fun ⟨t,b⟩ => (nonhalt full t b).elim,fun ⟨n,b⟩ => (all n b).elim⟩,
      fun t b => (nonhalt full t b).elim⟩

end QuickCut
#print axioms QuickCut.whole200
#print axioms QuickCut.invalid
#print axioms QuickCut.exactCriterion
