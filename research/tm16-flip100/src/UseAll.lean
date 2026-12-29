import Boundary
/-! A missing slot can be enforced by erasing a slot not read in the prefix. -/
set_option autoImplicit false
namespace FlipBound
open ZeroStart
variable {n : ℕ}

def erase (m : Machine n) (u : Fin n) (b : Bool) : Machine n :=
  fun q c => if q=u ∧ c=b then none else m q c

def Used (m : Machine n) (x : Zipper (Fin n)) (k : ℕ) (u : Fin n) (b : Bool) :=
  ∃ t<k, ∃ y, iter (tick m) x t=some y ∧ y.state=u ∧ front y.fore=b

theorem usedOrErase (m : Machine n) (x : Zipper (Fin n)) (i k : ℕ)
    (u : Fin n) (b : Bool) (h : follows m x i k=true) :
    Used m x k u b ∨ follows (erase m u b) x i k=true := by
  induction k generalizing x i with
  | zero => exact Or.inr rfl
  | succ k ih =>
    by_cases e : x.state=u ∧ front x.fore=b
    · exact Or.inl ⟨0,by omega,x,rfl,e⟩
    have eq : erase m u b x.state (front x.fore)=m x.state (front x.fore) :=
      ite_eq_right e
    rw [follows] at h
    cases a : m x.state (front x.fore) with
    | none => simp [a] at h
    | some z =>
      obtain ⟨w,d,q⟩ := z
      simp only [a,Bool.and_eq_true] at h
      rcases ih _ _ h.2 with ⟨t,lt,y,r,s⟩|r
      · have step : iter (tick m) x 1=some (swing x.back x.fore (w,d,q)) := by
          change tick m x=_
          rw [tick,a]; rfl
        exact Or.inl ⟨1+t,by omega,y,followed step r,s⟩
      · right
        rw [follows,eq,a]
        simp only [Bool.and_eq_true]
        exact ⟨h.1,r⟩

theorem allUsed (k : ℕ) (impossible : ¬possible n k) (m : Machine n) (s : Fin n)
    (h : follows m (seed s) 17 k=true) (u : Fin n) (b : Bool) :
    Used m (seed s) k u b := by
  rcases usedOrErase _ _ _ _ u b h with hit|ok
  · exact hit
  · exact (impossible ⟨_,s,ok,u,b,by simp [erase]⟩).elim

theorem use34 (m : Machine 17) (s : Fin 17) (h : matches174 m s=true) :
    ∀ u b, Used m (seed s) 174 u b := by
  apply allUsed _ _ _ _ h
  rintro ⟨v,i,f,a⟩
  exact noHole v i f a
end FlipBound
#print axioms FlipBound.use34
