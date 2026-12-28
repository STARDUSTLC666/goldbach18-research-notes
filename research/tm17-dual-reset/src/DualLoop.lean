import DualPath
/-! A finite window with an arbitrary left context can recur with that
context extended. Padding on the right is erased only after proving
equality on the infinite tape. -/
set_option autoImplicit false
namespace TM17.Dual.Reset

def window (s : Fin 17) (w : Bits) (flag : Bool) (m : ℕ) : Tape 17 :=
  ⟨s,w,false,if flag then true :: zero m [] else zero m []⟩

theorem trim (s : Fin 17) (w : Bits) (flag : Bool) (m : ℕ) :
    view (window s w flag m) = view (window s w flag 0) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases flag with
      | false => exact (allZero_zero m allZero_nil j).trans (allZero_nil j).symm
      | true =>
        cases j with
        | zero => rfl
        | succ j => exact (allZero_zero m allZero_nil j).trans (allZero_nil j).symm

theorem pump {o : Hole} {x : Config 17} {n : ℕ}
    (s : Fin 17) (flag : Bool) (p : Bits → Bits) (l : Bits) (m : ℕ)
    (k r : ℕ) (advance : Bits → Bits)
    (pre : Path o n x (view (window s (p l) flag m)))
    (positive : 0<k)
    (h : ∀ w, check o k (window s (p w) flag 0) =
      some (window s (p (advance w)) flag r)) : Result o x none := by
  rw [trim] at pre
  apply pre.lift
  apply forever (P := fun c => ∃ v, c = view (window s (p v) flag 0)) _ ⟨l,rfl⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨_,k,positive,cert o k _ _ (h w),_,trim _ _ _ _⟩

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.pump
