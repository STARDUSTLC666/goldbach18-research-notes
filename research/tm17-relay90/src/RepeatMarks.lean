import RepeatSpan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
/-! A repeated run with at most b marks initially can never have
more than b+t-1 marks if the second visit is at time t. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Repeat
variable {k : ℕ} {m : Machine k} {x y : Config k} {i j t b : ℕ}

def few (x : Config k) (b : ℕ) :=
  ∃ s : Finset ℤ, s.card ≤ b ∧ ∀ z, x.2 z=true → z ∈ s

theorem few.next (e : few x b) (g : step m x=some y) : few y (b+1) := by
  obtain ⟨xs,le,h⟩ := e
  unfold step at g
  obtain ⟨⟨bit,d,state⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  let v : ℤ := if d then 1 else -1
  let s := insert (0:ℤ) xs
  let f := fun z : ℤ => z-v
  refine ⟨s.image f,Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right le _)),?_⟩
  intro z val
  change (if z+v=0 then bit else x.2 (z+v))=true at val
  apply Finset.mem_image.mpr
  refine ⟨z+v,Finset.mem_insert.mpr ?_,by unfold f;omega⟩
  split at val
  · exact .inl (by assumption)
  exact .inr (h _ val)

theorem few.after (e : few x b) (g : run m x t=some y) : few y (b+t) := by
  induction t generalizing y with
  | zero =>
    change some x=some y at g
    obtain rfl := Option.some.inj g
    exact e
  | succ t ih =>
    change (run m x t).bind (step m)=some y at g
    cases h : run m x t with
    | none => rw [h] at g;contradiction
    | some z =>
      rw [h] at g
      exact (ih h).next g

theorem markLimit (e : few x b) (lt : i<j) (same : run m x i=run m x j)
    (g : run m x t=some y) : few y (b+j-1) := by
  obtain ⟨w,l,r⟩ := earlier lt same t
  obtain ⟨s,le,h⟩ := e.after (r.trans g)
  exact ⟨s,by omega,h⟩

end TM17.Repeat
#print axioms TM17.Repeat.few.after
#print axioms TM17.Repeat.markLimit
