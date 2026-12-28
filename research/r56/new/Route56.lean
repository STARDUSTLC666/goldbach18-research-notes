import Terminal56
/-! An explicit syntactic class. Each of the seven free rows
has seven choices for reading one and three for reading zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Goldbach18.Port56
variable {f : Plug}

def Routed (f : Plug) : Prop :=
  (∀ i, ∃ j, act (board f) (names i) true = some (true,true,names j)) ∧
  (∀ i, act (board f) (names i) false = some (false,true,14) ∨
        act (board f) (names i) false = some (false,false,2) ∨
        act (board f) (names i) false = some (false,false,15))

theorem Routed.reader (h : Routed f) : Nonempty (Reader f 7) := by
  choose n on using h.1
  let t := fun i => decide (act (board f) (names i) false=some (false,true,14))
  refine ⟨⟨names,0,n,t,rfl,fun i l r => Run.ofGo (Go.stepR (on i) l r),?_⟩⟩
  intro i a l r
  unfold t
  simp only [decide_eq_true_eq]
  split
  · rename_i yes
    exact Run.ofGo (Go.stepR yes (one (a+3) (false::l)) r)
  rename_i no
  have finish (z : Fin 18) (s : act (board f) (names i) false=some (false,false,z))
      (u : act (board f) z true=some (true,false,2)) :
      Run (board f) (R (names i) (one (a+3) (false::l)) (false::r)) (bad a l r) := by
    have x := Go.stepL s (one (a+3) (false::l)) r
    have y := Go.stepL u (one (a+2) (false::l)) (false::r)
    have m := Go.sweepL (show act (board f) 2 true=some (true,false,2) from rfl)
      (a+2) (false::l) (true::false::r)
    rw [rep_push] at m
    have e := Go.stepL (show act (board f) 2 false=some (false,false,15) from rfl)
      l (one (a+3) (false::r))
    exact Run.ofGo (((x.plus y).plus m).plus e)
  rcases (h.2 i).resolve_left no with v|v
  · exact finish 2 v rfl
  exact finish 15 v rfl

theorem Routed.small_error (h : Routed f) :
    ∃ q, 2≤q ∧ q≤11 ∧ ¬RightAtTwo f q := by
  obtain ⟨d⟩ := h.reader
  exact d.at_most_eleven le_rfl

theorem routed_sharp : IsGreatest {m : ℕ | ∃ f, Routed f ∧
    ∀ q, 2≤q → q ≤ m → RightAtTwo f q} 10 := by
  constructor
  · exact ⟨finiteRows,by unfold Routed; decide +kernel,fun q h j => (finite_limit q h).mpr (.inr j)⟩
  rintro m ⟨g,h,t⟩
  obtain ⟨q,lo,hi,z⟩ := h.small_error
  exact le_of_not_gt (fun u => z (t q lo (show q ≤ m by omega)))

end Goldbach18.Port56
#print axioms Goldbach18.Port56.Routed.small_error
#print axioms Goldbach18.Port56.routed_sharp
