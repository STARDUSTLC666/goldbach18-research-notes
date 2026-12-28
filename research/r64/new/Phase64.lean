import Drift64
/-! Every phase of a cyclic replay has a bounded right component before
the arbitrary suffix is attached. At every phase the suffix can be
replaced without destroying the infinite continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
namespace Goldbach18.Drift64
open Patch60

variable {r k t l i j : ℕ} {A : Machine 18} {d : Bool}
  {x y z : Tape 18} {u : Bits}

lemma replay_add (A : Machine 18) (d : Bool) (x : Tape 18) (t l : ℕ) :
    replay A d x (t+l)=(replay A d x t).bind (fun y => replay A d y l) := by
  induction l with
  | zero => cases h : replay A d x t <;> rfl
  | succ l ih =>
    change (replay A d x (t+l)).bind _=_
    rw [ih]
    cases h : replay A d x t <;> rfl

lemma width (h : replay A d x t=some y) :
    y.right.length ≤ x.right.length + t := by
  induction t generalizing y with
  | zero => cases h;exact le_rfl
  | succ t ih =>
    change (replay A d x t).bind (guard A d)=some y at h
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mv,_,e⟩ := Option.bind_eq_some_iff.mp b
    have le := ih a
    split at e
    · cases e
      unfold moveTape
      split <;> simp only [List.length_tail,List.length_cons] <;> omega
    contradiction

theorem phase (f : replay A d x k=some y) (g : clip d j y=x)
    (pos : 0<k) (u : Bits) (t : ℕ) :
    ∃ z v l, run A (view (attach d x u)) t=some (view (attach d z v)) ∧
      replay A d z l=some y ∧ z.right.length≤x.right.length+k := by
  induction t using Nat.strong_induction_on generalizing u with
  | ind t ih =>
    rcases le_or_gt t k with a|a
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
      rw [replay_add] at f
      obtain ⟨z,q,b⟩ := Option.bind_eq_some_iff.mp f
      exact ⟨z,u,m,iterate_sound (unrestricted q u),b,by have := width q;omega⟩
    obtain ⟨v,b⟩ := pump f g u
    obtain ⟨z,w,l,h,c,e⟩ := ih (t-k) (by omega) v
    exact ⟨z,w,l,by rw [← Nat.add_sub_of_le a.le,run_add,b];exact h,c,e⟩

def Never {r : ℕ} (M : Machine r) (c : Config r) :=
  ∀ t : ℕ, ∃ b, run M c t=some b

theorem continuing (f : replay A d x k=some y) (g : clip d j y=x)
    (pos : 0<k) (b : replay A d z l=some y) (u : Bits) :
    Never A (view (attach d z u)) := by
  intro t
  rcases le_or_gt t l with a|a
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [replay_add] at b
    obtain ⟨w,q,_⟩ := Option.bind_eq_some_iff.mp b
    exact ⟨_,iterate_sound (unrestricted q u)⟩
  let v := (known d y).drop j ++ u
  have p : run A (view (attach d z u)) l=some (view (attach d x v)) := by
    rw [iterate_sound (unrestricted b u)]
    exact congrArg some (by rw [← rejoin d j y u,g])
  obtain ⟨w,s,m,q,_⟩ := phase f g pos v (t-l)
  exact ⟨_,by rw [← Nat.add_sub_of_le a.le,run_add,p];exact q⟩

end Goldbach18.Drift64
#print axioms Goldbach18.Drift64.phase
#print axioms Goldbach18.Drift64.continuing
