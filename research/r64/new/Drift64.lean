import Window64
/-! A guarded trace with a returning window can be repeated indefinitely.
Every extension of the original read table preserves all these runs. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
namespace Goldbach18.Drift64
open Patch60 Cross49 Change62

variable {r p q n k j : ℕ} {A : Machine 18} {d : Bool}
  {x y : Tape 18} {M : Machine r} {e : Fin 18 → Fin r} {z : Fin r}

def window (x : Tape 18) (d : Bool) (j : ℕ) :=
  clip d j (attach d x (List.replicate j false))

local instance (p q : ℕ) : Decidable (Terminates p q) := by unfold Terminates;infer_instance

/-- Direction true places the unknown suffix on the left. -/
def check (A : Machine 18) (p q n : ℕ) (d : Bool) (k j : ℕ) : Bool :=
  match snap A 14 p q n with
  | none => false
  | some x =>
    let a := window x d j
    match replay A d a k with
    | none => false
    | some b => decide (1≤p ∧ 2≤q ∧ Terminates p q ∧ 0<k ∧ clip d j b=a)

theorem pump (f : replay A d x k=some y) (g : clip d j y=x) (u : Bits) :
    ∃ v, run A (view (attach d x u)) k=some (view (attach d x v)) := by
  refine ⟨(known d y).drop j ++ u,?_⟩
  rw [iterate_sound (unrestricted f u)]
  exact congrArg some (by rw [← rejoin d j y u,g])

theorem unbounded (e₀ : snap A 14 p q n=some x)
    (f : replay A d (window x d j) k=some y) (g : clip d j y=window x d j)
    (hk : 0<k) (i : ℕ) :
    ∃ t u, i≤t ∧ run A (pair 14 p q) t=some (view (attach d (window x d j) u)) := by
  induction i with
  | zero =>
    obtain ⟨u,eq⟩ := initial d j x
    exact ⟨n,u,Nat.zero_le _,(correct e₀).trans (congrArg some eq)⟩
  | succ i ih =>
    obtain ⟨t,u,b,a⟩ := ih
    obtain ⟨v,c⟩ := pump f g u
    refine ⟨t+k,v,by omega,?_⟩
    rw [run_add,a]
    exact c

theorem lifted (h : Extends A M e) (ok : check A p q n d k j=true) :
    ¬Valid M (e 14) z := by
  intro v
  simp only [check] at ok
  split at ok
  · contradiction
  next x hx =>
    split at ok
    · contradiction
    next y hy =>
      obtain ⟨hp,hq,T,hk,g⟩ := of_decide_eq_true ok
      obtain ⟨l,sz,_,stop⟩ := upper v hp hq T
      obtain ⟨t,u,b,a⟩ := unbounded hx hy g hk (l+1)
      have reach : run M (pair (e 14) p q) t=some
          (lift e (view (attach d (window x d j) u))) := h.run a
      obtain ⟨m,lm,_⟩ := after (v.stops sz) stop reach
      omega

theorem sound {M : Machine 18} {z : Fin 18} (h : Extends A M id)
    (ok : check A p q n d k j=true) : ¬Valid M 14 z :=
  lifted (A:=A) (M:=M) (e:=id) (z:=z) h ok

end Goldbach18.Drift64
#print axioms Goldbach18.Drift64.pump
#print axioms Goldbach18.Drift64.unbounded
#print axioms Goldbach18.Drift64.lifted
#print axioms Goldbach18.Drift64.sound
