import HistoryMap
/-! In the canonical names, Q0 and M0 are the only redirectable
arrows. Their choices are independent. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Next.History
open Touch
variable {k : ℕ} {M : Machine k} {f : Slot → Fin k}
variable {a : Config k} {offset : ℕ}

theorem notSelf (h : Fits M f) : f (3,true)≠f (basis 3) := by
  intro e
  have g : f (basis 15)=f (3,true) :=
    (propagate h e true (by decide +kernel) (by decide +kernel)).2
  have h' : (15 : Fin 17)=3 := distinct h (g.trans e)
  revert h'
  decide

theorem allowed (h : Fits M f) (p : Slot) (i : Fin 17) (e : f p=f (basis i)) :
    i=dst p ∨ (p=(16,false) ∧ i=3) ∨ (p=(12,false) ∧ i=13) := by
  rcases options p i (compatible h _ e) with v|⟨g,rfl⟩|g
  · exact .inl v
  · rcases g with rfl|rfl
    · exact (notSelf h e).elim
    exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr g)

def redirect (q r : Bool) (p : Slot) : Fin 17 :=
  if p=(16,false) ∧ q=true then 3 else
  if p=(12,false) ∧ r=true then 13 else dst p

def variant (q r : Bool) : Machine 17 := fun i =>
  (some (send (redirect q r) (i,false)),some (send (redirect q r) (i,true)))

theorem action (q r : Bool) (i : Fin 17) (b : Bool) :
    act (variant q r) i b=some (send (redirect q r) (i,b)) := by cases b <;> rfl

theorem actual (h : Fits M f) (le : k≤17) :
    ∃ q r, f=(f ∘ basis) ∘ redirect q r := by
  let q := decide (f (16,false)=f (basis 3))
  let r := decide (f (12,false)=f (basis 13))
  refine ⟨q,r,?_⟩
  funext p
  change f p=f (basis (redirect q r p))
  unfold redirect
  split
  · rename_i hq
    rw [hq.1]
    exact of_decide_eq_true hq.2
  rename_i hq
  split
  · rename_i hr
    rw [hr.1]
    exact of_decide_eq_true hr.2
  rename_i hr
  obtain ⟨i,e⟩ := (names h le).2 (f p)
  rcases allowed h p i e.symm with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.symm
  · exact (hq ⟨rfl,decide_eq_true e.symm⟩).elim
  exact (hr ⟨rfl,decide_eq_true e.symm⟩).elim

theorem classify (h : Redirects M f a offset) (le : k≤17) :
    k=17 ∧ Function.Bijective (f ∘ basis) ∧ ∃ q r, f=(f ∘ basis) ∘ redirect q r ∧
      ∀ j b, act M (f (basis j)) b=
        (act (variant q r) j b).map (mapped (f ∘ basis)) := by
  have g := fits h
  obtain ⟨q,r,e⟩ := actual g le
  refine ⟨le_antisymm le (minimum g),names g le,q,r,e,?_⟩
  intro j b
  rw [row g,action,Option.map_some]
  change some ((out (j,b)).1,(out (j,b)).2,f (j,b))=
    some ((out (j,b)).1,(out (j,b)).2,((f ∘ basis) ∘ redirect q r) (j,b))
  exact congrArg (fun s => some ((out (j,b)).1,(out (j,b)).2,s)) (congrFun e _)

theorem choices {q r q' r' : Bool} (h : variant q r=variant q' r') :
    q=q' ∧ r=r' := by
  have g : ∀ u v w x, redirect u v (16,false)=redirect w x (16,false) →
      redirect u v (12,false)=redirect w x (12,false) → u=w ∧ v=x := by decide +kernel
  apply g
  · have e := congrArg (fun m => act m 16 false) h
    rw [action,action] at e
    exact congrArg (fun s : Move 17 => s.2.2) (Option.some.inj e)
  have e := congrArg (fun m => act m 12 false) h
  rw [action,action] at e
  exact congrArg (fun s : Move 17 => s.2.2) (Option.some.inj e)

end TM17.Next.History
#print axioms TM17.Next.History.notSelf
#print axioms TM17.Next.History.classify
#print axioms TM17.Next.History.choices
