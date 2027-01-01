import Rules201
import GateCertified
/-! Specify only written bits and directions from a blank tape.
Control numbering and visits are not stipulated. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 55000
namespace QuickCut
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

theorem shorten {σ : Type} (m : Rules σ) (x : Zipper σ) (i k j : ℕ)
    (le : j ≤ k) (h : follows m x i k=true) : follows m x i j=true := by
  induction k generalizing x i j with
  | zero =>
    have z : j=0 := by omega
    rw [z]; rfl
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [follows] at h ⊢
      cases e : m x.state (front x.fore) with
      | none => simp [e] at h
      | some a =>
        obtain ⟨w,d,s⟩ := a
        simp only [e,Bool.and_eq_true] at h ⊢
        exact ⟨h.1,ih _ _ j (by omega) h.2⟩


def possible (n k : ℕ) : Prop :=
  ∃ (m : Machine n) (s : Fin n), follows m (seed s) 16 k=true ∧ ∃ u b, m u b=none

def quick : Machine 16 := fun q b => some (QuickStream.table q b)
theorem quick201 : follows quick (seed 0) 16 201=true := by decide +kernel
theorem split201 : follows QuickStream.Gate17.rule (seed 0) 16 201=true := by decide +kernel
theorem bits201 : checkReads [] [] 16 201=true := by decide +kernel

def near : Machine 16
  | 0,false => some (true,false,12)
  | 0,true => some (true,false,1)
  | 1,false => some (false,false,5)
  | 1,true => some (false,false,1)
  | 2,false => some (false,false,0)
  | 2,true => some (true,true,2)
  | 3,false => some (false,false,9)
  | 3,true => some (false,true,4)
  | 4,false => some (true,false,6)
  | 4,true => some (true,true,4)
  | 5,false => some (true,false,11)
  | 5,true => some (true,false,5)
  | 6,false => some (false,false,3)
  | 6,true => some (false,false,0)
  | 7,false => some (false,true,12)
  | 7,true => some (true,true,7)
  | 8,false => some (false,true,14)
  | 8,true => some (true,true,8)
  | 9,false => some (false,true,9)
  | 9,true => some (false,true,4)
  | 10,false => some (false,true,2)
  | 10,true => some (true,false,4)
  | 11,false => some (false,true,8)
  | 11,true => some (false,true,7)
  | 12,false => some (true,true,15)
  | 12,true => some (true,false,10)
  | 13,false => some (true,true,13)
  | 13,true => some (true,true,2)
  | 14,false => some (false,true,13)
  | 14,true => some (false,true,10)
  | _,false => none
  | _,true => some (true,false,0)

theorem near200 : follows near (seed 0) 16 200=true := by decide +kernel
theorem lower : possible 16 200 := ⟨near,0,near200,15,false,rfl⟩
end QuickCut
#print axioms QuickCut.quick201
#print axioms QuickCut.split201
#print axioms QuickCut.near200
