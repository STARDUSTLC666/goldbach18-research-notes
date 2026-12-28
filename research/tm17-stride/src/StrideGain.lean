import StrideLine
/-! Comparison with the original Dual17 scan from the very same input.
Even candidates pay for the additional Q0 write. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Stride
open Dual (Slot pair' signal successTime dropTime)
variable {p q : ℕ}

/-- The cost avoided at each rejection is that of the skipped pair,
minus one move to extend the right word by its second new bit. -/
def saved : ℕ → ℕ → ℕ
  | 0,_ | 1,_ | 2,_ => 0
  | p+3,q =>
    if (p+3).Prime ∧ q.Prime then 0
    else (dropTime (p+2) (q+1) - 1) + saved (p+1) (q+2)

theorem dropBound (p q : ℕ) : p+5 ≤ dropTime p q := by
  unfold dropTime
  split <;> simp only [Dual.leftTime,Dual.rightTime] <;> omega

theorem exactTime (hp : p%2=1) (hq : 3≤q) (oq : q%2=1) :
    lineTime p q + saved p q = Dual.lineTime p q := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    match p with
    | 0 | 2 => omega
    | 1 => rfl
    | k+3 =>
      rw [lineTime,saved,Dual.lineTime]
      by_cases good : (k+3).Prime ∧ q.Prime
      · rw [ite_eq_left good,ite_eq_left good,ite_eq_left good,Nat.add_zero]
      have bad : ¬((k+2).Prime ∧ (q+1).Prime) := fun h => skipEven hq oq h.2
      rw [ite_eq_right good,ite_eq_right good,ite_eq_right good,
        Dual.lineTime,ite_eq_right bad]
      rw [show k+1+2=k+3 by omega,show q+1+1=q+2 by omega]
      have ih0 := ih (k+1) (by omega) (by omega) (q:=q+2) (by omega) (by omega)
      have := dropBound (k+2) (q+1)
      omega

theorem strictGain (hp : 3≤p) (op : p%2=1) (hq : 3≤q) (oq : q%2=1)
    (bad : ¬(p.Prime ∧ q.Prime)) :
    lineTime p q + (p+3) ≤ Dual.lineTime p q := by
  rw [←exactTime op hq oq]
  obtain ⟨k,rfl⟩ : ∃ k,p=k+3 := ⟨p-3,by omega⟩
  rw [saved,ite_eq_right bad]
  have := dropBound (k+2) (q+1)
  omega

/-- The input still needs to be supplied. The statement concerns one even sum. -/
theorem sumIff (o : Slot) {n : ℕ} (hn : 6≤n) (even : n%2=0) :
    (∃ c, reaches (board o) (pair' (n-3) 3) c ∧ atSlot c) ↔
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n := by
  rw [visitIff o (by omega : (n-3)%2=1) (by decide : 3≤3) (by decide)]
  constructor
  · rintro ⟨a,b,ha,hb,sum,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  · rintro ⟨a,b,ha,hb,sum⟩
    by_cases le : 3≤b
    · exact ⟨a,b,ha,hb,by omega,le⟩
    exact ⟨b,a,hb,ha,by omega,by omega⟩

/-- Test case adapted from DualRun.lean, with the new time function. -/
theorem row98 (o : Slot) :
    FirstSlot o (pair' 89 9) (lineTime 89 9) (signal 79 19) := by
  apply (firstSlotIff o (by decide : 89%2=1) (by decide : 3≤9) (by decide) _ _).mpr
  refine ⟨rfl,79,19,⟨⟨by decide,by decide,rfl,by decide⟩,?_⟩,rfl⟩
  rintro a b ⟨ha,hb,h,lo⟩
  by_contra! lt
  have all : ∀ z : Fin 19, 9≤z.val → ¬((98-z.val).Prime ∧ z.val.Prime) := by
    decide +kernel
  exact all ⟨b,lt⟩ lo ⟨by change (98-b).Prime; rwa [show 98-b=a by omega],hb⟩

end TM17.Stride
#print axioms TM17.Stride.exactTime
#print axioms TM17.Stride.strictGain
#print axioms TM17.Stride.sumIff
#print axioms TM17.Stride.row98
