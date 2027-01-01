import Prefix201
/-! Determine the final observed read without assuming a further write,
direction or successor state. -/
set_option autoImplicit false
namespace QuickCut
open ZeroStart
variable {n : ℕ}

theorem terminal (m : Machine n) (k i : ℕ) (x : Zipper (Fin n))
    (h : follows m x i k=true) (r : checkReads x.back x.fore i (k+1)=true) :
    ∃ (q : ℕ → Fin n) (y : Zipper (Fin n)), q i=x.state ∧
      iter (tick m) x k=some y ∧ y.state=q (i+k) ∧ front y.fore=readBit (i+k) ∧
      ∀ j, i ≤ j → j < i+k →
        m (q j) (readBit j)=some (writeBit j,direction j,q (j+1)) := by
  induction k generalizing i x with
  | zero =>
    rw [checkReads] at r
    exact ⟨fun _ => x.state,x,rfl,rfl,rfl,eq_of_beq (Bool.and_eq_true _ _ |>.mp r).1,
      fun _ _ _ => by omega⟩
  | succ k ih =>
    rw [follows] at h
    cases e : m x.state (front x.fore) with
    | none => simp [e] at h
    | some a =>
      obtain ⟨w,d,s⟩ := a
      simp only [e,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,rfl⟩,g⟩ := h
      rw [checkReads] at r
      simp only [Bool.and_eq_true,beq_iff_eq] at r
      obtain ⟨q,y,a,b,c,f,v⟩ := ih (i+1) _ g (by
        cases d : direction i <;> simpa [swing,d] using r.2)
      have first : iter (tick m) x 1=some (swing x.back x.fore (writeBit i,direction i,s)) := by
        change tick m x=_
        rw [tick,e];rfl
      refine ⟨fun j => if j=i then x.state else q j,y,by simp,?_,?_,?_,?_⟩
      · rw [Nat.add_comm k 1]
        exact followed first b
      · dsimp only
        rw [ite_eq_right (by omega : ¬ i+(k+1)=i),show i+(k+1)=i+1+k by omega]
        exact c
      · rw [show i+(k+1)=i+1+k by omega]
        exact f
      intro j hj hi
      simp only [ite_eq_right (by omega : ¬ j+1=i)]
      rcases hj.eq_or_lt with same|lt
      · subst j
        rw [ite_eq_left (rfl : i=i),a]
        rw [r.1] at e
        cases d : direction i <;> simpa [swing,d] using e
      rw [ite_eq_right (by omega : ¬ j=i)]
      exact v _ (by omega) (by omega)

end QuickCut
#print axioms QuickCut.terminal
