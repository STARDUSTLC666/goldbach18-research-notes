import Tape68
/-! One head, unit speed. Agreement on an entire right ray can lose at
most one cell per step. No assumptions on the controller. -/
set_option autoImplicit false
namespace TM17

def Ray {k : ℕ} (r : ℕ) (x y : Config k) : Prop :=
  x.1=y.1 ∧ ∀ i : ℤ, -(r:ℤ)≤i → x.2 i=y.2 i

namespace Ray
variable {k : ℕ} {r n t : ℕ} {x y a b : Config k} {M : Machine k}

theorem shrink (h : Ray r x y) (le : n≤r) : Ray n x y :=
  ⟨h.1,fun i hi => h.2 i (by omega)⟩

theorem next (h : Ray (r+1) x y) (xa : step M x=some a) (yb : step M y=some b) :
    Ray r a b := by
  unfold step at xa yb
  have here := h.2 0 (by omega)
  rw [h.1,here] at xa
  obtain ⟨⟨v,d,s⟩,e,rfl⟩ := Option.map_eq_some_iff.mp xa
  dsimp only at yb
  rw [e] at yb
  obtain rfl := Option.some.inj yb
  refine ⟨rfl,?_⟩
  intro i hi
  change (if i+(if d then (1:ℤ) else -1)=0 then v else x.2 _)=
    (if i+(if d then (1:ℤ) else -1)=0 then v else y.2 _)
  rw [h.2 (i+(if d then (1:ℤ) else -1)) (by split <;> omega)]

theorem after (h : Ray (r+t) x y)
    (xa : run M x t=some a) (yb : run M y t=some b) : Ray r a b := by
  induction t generalizing r a b with
  | zero =>
    obtain rfl := Option.some.inj xa
    obtain rfl := Option.some.inj yb
    exact h
  | succ t ih =>
    change (run M x t).bind (step M)=some a at xa
    change (run M y t).bind (step M)=some b at yb
    obtain ⟨x',u,g⟩ := Option.bind_eq_some_iff.mp xa
    obtain ⟨y',v,f⟩ := Option.bind_eq_some_iff.mp yb
    exact (ih (r:=r+1) (h.shrink (by omega)) u v).next g f

end Ray
end TM17
#print axioms TM17.Ray.after
