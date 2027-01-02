import SwitchMachine
import SwitchBoot
/-! Two marks at distances n-4 and n-2. The initial state is always zero. -/
set_option autoImplicit false
namespace TM104.Switch
open ZeroStart S

def input (m : Mode) (n : ℕ) : Frame m := (0,fun i => decide (i=(n:ℤ)-4 ∨ i=(n:ℤ)-2))
def blank (m : Mode) : Frame m := (0,fun _ => false)

theorem sparse (k i : ℕ) :
    (pad false k [true,false,true,false,false,false]).getD i false=true ↔ i=k ∨ i=k+2 := by
  induction k generalizing i with
  | zero =>
    change [true,false,true,false,false,false].getD i false=true ↔ _
    iterate 6
      cases i
      · decide
      rename_i i
    change false=true ↔ _
    simp
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => simp
    | succ i => simpa using ih i

theorem quiet (i : Nat) : [false,false,false,false].getD i false=false := by
  iterate 4
    cases i
    · rfl
    rename_i i
  rfl

theorem geometry (m : Mode) (n : ℕ) (big : 4 ≤ n) : input m n=view m (start n 2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  apply Bool.eq_iff_iff.mpr
  cases i with
  | ofNat i =>
    change decide (_ ∨ _)=true ↔ (pad false (n-2-2) [true,false,true,false,false,false]).getD i false=true
    rw [decide_eq_true_iff,sparse]
    generalize h : Int.ofNat i = x
    have t : (i:ℤ)=x := h
    omega
  | negSucc i =>
    change decide (_ ∨ _)=true ↔ [false,false,false,false].getD i false=true
    rw [decide_eq_true_iff,quiet]
    have z : Int.negSucc i < 0 := Int.negSucc_lt_zero _
    simp only [Bool.false_eq_true,iff_false]
    omega


theorem blankNever (m : Mode) (t : ℕ) : ¬ Stops (step m) (blank m) t := by
  have e : blank m=view m (seed N) := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> simp [view,seed,cells,blank]
  rw [e]
  have drift : ∀ i, iter (tick prog) (seed N) i=some ⟨N,pad true i [],[]⟩ := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change (iter _ _ i).bind _ = _
      rw [ih,pad_s]
      rfl
  rintro ⟨y,r,s⟩
  have h := project m (drift (t+1))
  change (iter _ _ t).bind _ = _ at h
  rw [r] at h
  change step m y=some _ at h
  rw [s] at h
  contradiction

theorem delay (n t : ℕ) (z : Zipper S) (hn : 4≤n)
    (h : iter (tick prog) (start n 2) t=some z) (die : tick prog z=none) : n≤t+3 := by
  have g := reach n 2 (by omega)
  have b := (stop_split g (show Stops (tick prog) (start n 2) t from ⟨_,h,die⟩)).1
  omega

end TM104.Switch
#print axioms TM104.Switch.geometry
#print axioms TM104.Switch.blankNever
