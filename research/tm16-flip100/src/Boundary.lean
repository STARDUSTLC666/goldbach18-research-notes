import Sharp174
/-! Cutoff for machines with at least one missing instruction.
The 16-state examples are lower bounds on the attainable lengths only. -/
set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 15000000
namespace FlipBound
open ZeroStart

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

def near17 : Machine 17
  | 0, false => some (false,false,2)
  | 0, true => some (false,false,14)
  | 1, false => some (false,false,6)
  | 1, true => some (true,false,1)
  | 2, false => some (false,false,8)
  | 2, true => some (false,true,3)
  | 3, false => some (true,false,0)
  | 3, true => some (true,true,15)
  | 4, false => some (true,false,3)
  | 4, true => some (true,true,16)
  | 5, false => some (true,false,14)
  | 5, true => some (true,true,5)
  | 6, false => some (true,false,12)
  | 6, true => some (true,false,5)
  | 7, false => some (false,true,10)
  | 7, true => some (false,true,13)
  | 8, false => some (false,true,8)
  | 8, true => some (false,true,3)
  | 9, false => some (false,true,7)
  | 9, true => some (true,true,11)
  | 10, false => some (false,true,4)
  | 10, true => some (true,false,3)
  | 11, false => some (false,true,5)
  | 11, true => none
  | 12, false => some (false,true,16)
  | 12, true => some (false,true,9)
  | 13, false => some (true,true,16)
  | 13, true => some (true,true,13)
  | 14, false => some (false,true,4)
  | 14, true => some (false,false,1)
  | 15, false => some (false,true,10)
  | 15, true => some (true,true,3)
  | _, false => some (false,false,14)
  | _, true => some (true,true,9)

theorem prefix173 : follows near17 (seed 6) 17 173=true := by decide +kernel

def total16 : Machine 16
  | 0, false => some (true,false,6)
  | 0, true => some (false,false,2)
  | 1, false => some (false,false,5)
  | 1, true => some (false,false,3)
  | 2, false => some (false,false,0)
  | 2, true => some (true,false,2)
  | 3, false => some (false,true,8)
  | 3, true => some (true,false,4)
  | 4, false => some (true,false,1)
  | 4, true => some (true,false,0)
  | 5, false => some (false,true,5)
  | 5, true => some (false,true,10)
  | 6, false => some (false,true,11)
  | 6, true => some (false,true,12)
  | 7, false => some (false,true,3)
  | 7, true => some (false,true,13)
  | 8, false => some (true,false,10)
  | 8, true => some (true,true,2)
  | 9, false => some (false,true,3)
  | 9, true => some (true,true,10)
  | 10, false => some (true,false,15)
  | 10, true => some (true,true,9)
  | 11, false => some (false,true,7)
  | 11, true => some (true,true,11)
  | 12, false => some (true,true,2)
  | 12, true => some (true,true,13)
  | 13, false => some (false,true,9)
  | 13, true => some (true,true,12)
  | 14, false => some (false,false,4)
  | 14, true => some (false,false,2)
  | _, false => some (false,false,1)
  | _, true => some (false,false,14)

theorem prefix126 : follows total16 (seed 0) 17 126=true := by decide +kernel

def near16 : Machine 16
  | 0, false => some (false,false,2)
  | 0, true => some (false,false,9)
  | 1, false => some (false,false,5)
  | 1, true => some (true,false,1)
  | 2, false => some (false,false,7)
  | 2, true => some (false,false,1)
  | 3, false => some (true,false,0)
  | 3, true => some (true,true,6)
  | 4, false => some (true,false,3)
  | 4, true => some (true,true,0)
  | 5, false => some (true,false,11)
  | 5, true => some (true,false,5)
  | 6, false => some (false,true,10)
  | 6, true => some (true,true,3)
  | 7, false => some (false,true,7)
  | 7, true => some (false,true,3)
  | 8, false => some (false,true,13)
  | 8, true => some (true,true,8)
  | 9, false => some (false,true,4)
  | 9, true => some (false,false,1)
  | 10, false => some (false,true,14)
  | 10, true => some (true,false,3)
  | 11, false => some (false,true,8)
  | 11, true => some (false,true,15)
  | 12, false => some (true,true,0)
  | 12, true => some (true,true,12)
  | 13, false => some (false,true,9)
  | 13, true => some (false,true,12)
  | 14, false => some (true,false,2)
  | 14, true => some (true,true,14)
  | _, false => none
  | _, true => some (true,true,10)

theorem prefix120 : follows near16 (seed 5) 17 120=true := by decide +kernel


/-- This compares all possible partial tables, including unreachable holes. -/
def possible (n k : ℕ) : Prop :=
  ∃ (m : Machine n) (s : Fin n), follows m (seed s) 17 k=true ∧ ∃ u b,m u b=none

theorem cutoff : IsGreatest {k : ℕ | possible 17 k} 173 := by
  refine ⟨⟨near17,6,prefix173,11,true,rfl⟩,?_⟩
  rintro k ⟨m,s,h,b⟩
  by_contra! bad
  exact noHole m s (shorten m (seed s) 17 k 174 (by omega) h) b

theorem lower16 : possible 16 120 := ⟨near16,5,prefix120,15,false,rfl⟩
theorem complete16 : ∀ q b, (total16 q b).isSome=true := by decide +kernel

theorem run381 : follows actual18 (seed 0) 17 381=true := by decide +kernel
theorem fused381 : follows witness17 (seed 0) 17 381=true := by decide +kernel
theorem entireRange (k : ℕ) (lo : 174≤k) (hi : k≤381) :
    IsLeast {n : ℕ | ∃ (m : Machine n) (s : Fin n),follows m (seed s) 17 k=true} 17 ∧
    IsLeast {n : ℕ | possible n k} 18 := by
  constructor
  · refine ⟨⟨witness17,0,shorten _ _ _ _ _ hi fused381⟩,?_⟩
    rintro n ⟨m,s,h⟩
    exact (bounds m s (shorten _ _ _ _ _ lo h)).1
  · refine ⟨⟨actual18,0,shorten _ _ _ _ _ hi run381,17,false,rfl⟩,?_⟩
    rintro n ⟨m,s,h,hole⟩
    exact (bounds m s (shorten _ _ _ _ _ lo h)).2 hole
end FlipBound
#print axioms FlipBound.lower16
#print axioms FlipBound.prefix126
#print axioms FlipBound.cutoff
#print axioms FlipBound.entireRange
