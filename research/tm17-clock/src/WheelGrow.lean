import Thirty
import WheelEven
import WheelThree
import WheelL
import WheelGroup
/-! Infinitely many Q0 visits, with no repeated full configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Recover.Wheel

def Grows (q : Slot) (s : Fin 17) :=
  ∃ b d l, 1≤b ∧ 2≤d ∧ d≤5 ∧
    ∀ j : ℕ, Run (table q) (vacant s) (wheel (b+j*d) l)

variable {q : Slot} {s : Fin 17}

theorem iterateGrowth {b d t : ℕ} {l : Bits}
    (lo : 1≤b) (small : 2≤d) (big : d≤5)
    (start : Go (table q) t (vacant s) (wheel b l))
    (cycle : ∀ j : ℕ, Run1 (table q) (wheel (b+j*d) l) (wheel (b+j*d+d) l)) :
    Grows q s := by
  refine ⟨b,d,l,lo,small,big,?_⟩
  intro j
  induction j with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using Run.ofGo start
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ih.trans (cycle j).run

theorem far (h : Grows q s) (a : ℕ) :
    ∃ t x, run (table q) (blank s) t=some x ∧
      ∃ i : ℤ, x.2 i=true ∧ i < -(a:ℤ) := by
  obtain ⟨b,d,l,lo,small,_,f⟩ := h
  obtain ⟨t,g⟩ := f a
  have le := Nat.mul_le_mul_left a small
  obtain ⟨k,e⟩ : ∃ k, b+a*d=k+1 := ⟨b+a*d-1,by omega⟩
  rw [e] at g
  have u := iterate_sound g
  rw [view_vacant] at u
  refine ⟨_,_,u,Int.negSucc (k+2),?_,by omega⟩
  change (rep true (k+1) (false::l))[k]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)

theorem forever (h : Grows q s) (t : ℕ) : ¬Rows.HaltAt (table q) (blank s) t := by
  obtain ⟨u,x,g,i,v,l⟩ := far h t
  have := TM17.radius g i v
  rintro ⟨y,b,d⟩
  have dead : run (table q) (blank s) (t+1)=none := by
    change (run (table q) (blank s) t).bind _=none
    rw [b,Option.bind_some,d]
  rw [show u=t+1+(u-(t+1)) by omega,run_add,dead] at g
  contradiction

theorem distinct (h : Grows q s) {a b : ℕ} (lt : a<b) :
    run (table q) (blank s) a ≠ run (table q) (blank s) b := by
  intro bad
  obtain ⟨u,x,g,i,v,l⟩ := far h b
  obtain ⟨z,small,e⟩ := TM17.earlier lt bad u
  have := TM17.radius (e.trans g) i v
  omega

end TM17.Recover.Wheel
#print axioms TM17.Recover.Wheel.forever
#print axioms TM17.Recover.Wheel.distinct
