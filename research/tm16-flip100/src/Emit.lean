import FinGate
import Observed
/-! The compared word specifies only writes and directions. Any matching
run starts from empty left and right lists. All read bits are forced. -/
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000
namespace FlipBound
open ZeroStart
variable {n : ℕ}

def checkReads (l r : Bits) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    let y := swing l r (writeBit i,direction i,())
    (front r == readBit i) && checkReads y.back y.fore (i+1) k

def follows {σ : Type} (m : Rules σ) (x : Zipper σ) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    match m x.state (front x.fore) with
    | none => false
    | some (w,d,s) =>
      (w == writeBit i) && (d == direction i) &&
        follows m (swing x.back x.fore (w,d,s)) (i+1) k

theorem toSeq (m : Machine n) (k i : ℕ) (x : Zipper (Fin n))
    (h : follows m x i k=true) (r : checkReads x.back x.fore i k=true) :
    ∃ q : ℕ → Fin n, q i=x.state ∧ ∀ j, i ≤ j → j < i+k →
      m (q j) (readBit j)=some (writeBit j,direction j,q (j+1)) := by
  induction k generalizing i x with
  | zero => exact ⟨fun _ => x.state,rfl,fun _ _ _ => by omega⟩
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
      rw [r.1] at e
      obtain ⟨q,a,b⟩ := ih (i+1) _ g (by
        cases d : direction i <;> simpa [swing,d] using r.2)
      refine ⟨fun j => if j=i then x.state else q j,by simp,?_⟩
      intro j hj hi
      simp only [ite_eq_right (by omega : ¬ j+1=i)]
      rcases hj.eq_or_lt with same|lt
      · subst j
        rw [ite_eq_left (rfl : i=i),a]
        cases d : direction i <;> simpa [swing,d] using e
      rw [ite_eq_right (by omega : ¬ j=i)]
      exact b _ (by omega) (by omega)

def matches174 (m : Machine n) (s : Fin n) := follows m (seed s) 17 174
theorem bitOK : checkReads [] [] 17 174=true := by decide +kernel

open TM100.Flip in
theorem actual174 : follows prog (seed S.H) 17 174=true := by decide +kernel

/-- Merge X with D. Both read 1 in exactly the same way.
The resulting D0 is defined, so this is only a total witness. -/
def fuse (i : Fin 18) : Fin 17 := if h : i.val < 17 then ⟨i.val,h⟩ else 6
def witness17 : Machine 17 := fun s b =>
  let row := TM100.Flip.machine s.castSucc
  (if b then row.2 else row.1).map fun (w,d,q) => (w,d,fuse q)

theorem total17 : ∀ s b, (witness17 s b).isSome=true := by decide +kernel
theorem achieved : matches174 witness17 0=true := by decide +kernel
end FlipBound
#print axioms FlipBound.actual174
#print axioms FlipBound.achieved
