import Result
/-! The first sweep gives a uniform lower bound on each row's duration.
The induction follows the R96 clock method, with a new entry and end. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S

theorem sweepG (e i : ℕ) (le : i≤e) (l r : Bits) :
    ∃ z, iter watch (Lpos G (pad true e l) r) i=some z ∧ z.state=G := by
  induction i generalizing e r with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨e,rfl⟩ : ∃ v, e=v+1 := ⟨e-1,by omega⟩
    rw [pad_s]
    have one : iter watch (Lpos G (true::pad true e l) r) 1 =
        some (Lpos G (pad true e l) (false::r)) := rfl
    obtain ⟨z,h,w⟩ := ih e (by omega) (false::r)
    exact ⟨z,by rw [Nat.add_comm i 1];exact followed one h,w⟩

theorem exitG (e : ℕ) (l r : Bits) :
    iter watch (Lpos G (pad true e l) r) e =
      some (Lpos G l (pad false e r)) := by
  induction e generalizing r with
  | zero => rfl
  | succ e ih =>
    rw [pad_s true e l, ←pad_append false e r]
    rw [Nat.add_comm e 1,iter_add]
    exact ih _

theorem charge (n t : ℕ) (big : 6≤n) (y : Frame) (ne : row n ≠ y)
    (target : y.1=M) (h : iter observe (row n) t=some y) : n ≤ t+1 := by
  by_contra! short
  obtain ⟨a,rfl⟩ : ∃ a,n=a+6 := ⟨n-6,by omega⟩
  let l := [false,false,false,false]
  let r := [true,false,true,true,false]
  have head : iter watch (point (a+6-3) 3 [] []) 1 =
      some (Lpos G (pad true (a+1) l) r) := by
    unfold point
    rw [show a+6-3-1=a+1+1 by omega,pad_s]
    rfl
  have diff (z : Zipper S) (eq : iter watch (point (a+6-3) 3 [] []) t=some z) :
      z.state=M := by
    unfold row at h
    rw [iterObserve,eq] at h
    exact (congrArg Prod.fst (Option.some.inj h)).trans target
  cases t with
  | zero => exact ne (Option.some.inj h)
  | succ k =>
    by_cases small : k≤a+1
    · obtain ⟨z,e,g⟩ := sweepG _ _ small l r
      have d := diff z (by rw [Nat.add_comm k 1];exact followed head e)
      rw [g] at d
      contradiction
    have fin := followed head (exitG (a+1) l r)
    let w := pad false (a+1) r
    have first : iter watch (Lpos G l w) 1 =
        some (Lpos H [false,false,false] (false::w)) := rfl
    have second : iter watch (Lpos G l w) 2 =
        some (Lpos I [false,false] (true::false::w)) := rfl
    rcases (by omega : k+1=1+(a+1)+1 ∨ k+1=1+(a+1)+2) with eq|eq
    · have d : H=M := diff _ (eq.symm ▸ followed fin first)
      contradiction
    · have d : I=M := diff _ (eq.symm ▸ followed fin second)
      contradiction

theorem separate (n : ℕ) (big : 6≤n) : row n ≠ terminal n := by
  intro eq
  have e := congrArg (fun x : Frame => x.2 0) eq
  unfold row point at e
  rw [show n-3-1=n-5+1 by omega,pad_s] at e
  exact (by decide : true ≠ false) e
end TM16.Bridge
#print axioms TM16.Bridge.charge
