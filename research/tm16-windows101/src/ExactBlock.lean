import BlockExclude
import ReplayTape
/-! A 162-action internal fragment that forces all 34 slots on 17 states.
A different initial state, a prewritten tape and an arbitrary time shift
are allowed. No reachability or halting assumption enters the lower bound. -/
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000
namespace Windows
open ZeroStart

theorem known6 : test sample6 [] [] 16 sample6.size = true := by decide +kernel

theorem noHole (m : Machine 17) (s : Fin 17) (x : ℤ → Bool) (h : Emits sample6 m s x) :
    ¬∃ u b, m u b=none := by
  have c : Covers [] [] x := by intro j b g; cases j <;> simp [atCell] at g
  obtain ⟨q,_,step⟩ := toSeq sample6 m _ 16 s x [] [] c h known6
  have co : Block17.Consistent m (fun i => q (i-1)) := by
    intro i lo hi kn
    have a := step (i-1) (by omega) (by change i-1<16+162;omega) kn
    rw [show i-1+1=i+1-1 by omega] at a
    exact a
  exact Block17.exclude co

def addOne {n : ℕ} (hn : n ≤ 16) (m : Machine n) : Machine 17 :=
  fun s b => if v : s.val<n then
    (m ⟨s.val,v⟩ b).map fun a => (a.1,a.2.1,a.2.2.castLE (by omega : n ≤ 17))
  else none

theorem small {n : ℕ} (hn : n ≤ 16) (m : Machine n) (s : Fin n) (x : ℤ → Bool)
    (i k : ℕ) : follows sample6 (addOne hn m) (s.castLE (by omega : n ≤ 17)) x i k =
      follows sample6 m s x i k := by
  induction k generalizing i s x with
  | zero => rfl
  | succ k ih =>
    rw [follows,follows]
    simp only [addOne,Fin.val_castLE,dite_eq_left s.isLt,Fin.eta]
    cases m s (x 0) with
    | none => rfl
    | some a =>
      obtain ⟨w,d,u⟩ := a
      simp only [Option.map_some]
      exact congrArg (fun a => (w == writeBit sample6 i) && (d == direction sample6 i) && a)
        (ih u _ _)

theorem lower6 : Requires17 sample6 := by
  intro n m s x h
  by_contra! lt
  have hn : n ≤ 16 := by omega
  have a : Emits sample6 (addOne hn m) (s.castLE (by omega : n ≤ 17)) x := by
    unfold Emits
    rw [small]
    exact h
  exact noHole _ _ _ a ⟨16,false,by simp [addOne,show ¬(16:ℕ)<n by omega]⟩

theorem sharp6 : Exact sample6 903 :=
  sharp lower6 (by decide +kernel) (by decide +kernel)

def actual : Machine 18 := fun s b =>
  let row := TM100.Flip.machine s
  if b then row.2 else row.1

theorem exact162 :
    IsLeast {n : ℕ | ∃ (m : Machine n) (s : Fin n) (x : ℤ → Bool), Emits sample6 m s x} 17 ∧
    IsLeast {n : ℕ | ∃ (m : Machine n) (s : Fin n) (x : ℤ → Bool), Emits sample6 m s x ∧
      ∃ u b,m u b=none} 18 := by
  constructor
  · obtain ⟨x,_,h⟩ := sharp6.2.1
    refine ⟨⟨FlipBound.witness17,_,_,h⟩,?_⟩
    rintro n ⟨m,s,y,g⟩
    exact lower6 m s y g
  · have a : atTime sample6 actual 0 903 = true := by decide +kernel
    obtain ⟨x,_,h⟩ := found _ _ _ _ a
    refine ⟨⟨actual,_,_,h,17,false,rfl⟩,?_⟩
    rintro n ⟨m,s,y,g,hole⟩
    have lo := lower6 m s y g
    by_contra! smallN
    have eq : n=17 := by omega
    subst n
    exact noHole m s y g hole

end Windows
#print axioms Windows.exact162
#print axioms Windows.sharp6
