import EJUpper
/-! Sharp bound for every nonnegative length of the right word. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

theorem spaced (k : ℕ) :
    bead (true::pad false k [true])=some (5*k+4) := by
  induction k with
  | zero => rw [show pad false 0 [true]=[true] from rfl,bead];rfl
  | succ k ih =>
    rw [pad_s,bead,ih]
    change some (5+(5*k+4))=some (5*(k+1)+4)
    congr 1
    omega

theorem witness (n : ℕ) : ∃ l r : Bits, r.length=n ∧
    Stops step (view ⟨Q,l,r⟩) (max 13 (5*n)) := by
  by_cases h : n < 3
  · refine ⟨[true,true],List.replicate n false,by simp,?_⟩
    rw [halting]
    have e : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases e with rfl|rfl|rfl <;> simp [predict,readQ,front,rewind,leftRun,pad,List.replicate_succ,bead,delay]
  · obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    refine ⟨[true],false::pad false k [true],by simp [pad],?_⟩
    rw [halting,max_eq_right (by omega)]
    change delay 6 (bead (true::pad false k [true]))=some (5*(k+2))
    rw [spaced]
    change some (6+(5*k+4))=some (5*(k+2))
    congr 1
    omega

theorem sharp (n b : ℕ) :
    (∀ s l r, (r : Bits).length=n → ∀ t, Stops step (view ⟨s,l,r⟩) t → t≤b)
       ↔ max 13 (5*n) ≤ b := by
  constructor
  · intro h
    obtain ⟨l,r,e,ok⟩ := witness n
    exact h Q l r e _ ok
  · rintro h s l r rfl t stop
    exact (upper s l r t stop).trans h

end TM103.Stack
#print axioms TM103.Stack.sharp
