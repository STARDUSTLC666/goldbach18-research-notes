import Tail64
/-! A valid machine cannot eventually drift through a fixed finite window
on any legal input, including even totals that have prime decompositions. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
namespace Goldbach18.Drift64
open Patch60 Cross49 Rise56 Seed54

variable {r p q n k j : ℕ} {A : Machine 18} {d : Bool}
  {x y : Tape 18} {M : Machine r} {e : Fin 18 → Fin r} {o z : Fin r} {u : Bits}

theorem forever (h : Extends A M e) (f : replay A d x k=some y)
    (g : clip d j y=x) (pos : 0<k) {b : Tape 18} {l : ℕ} (part : replay A d b l=some y)
    (w : Bits) : Never M (lift e (view (attach d b w))) := by
  intro t
  obtain ⟨_,run₀⟩ := continuing f g pos part w t
  exact ⟨_,h.run run₀⟩

theorem forbidden (h : Extends A M e) (hp : 1≤p) (hq : 2≤q)
    (start : run M (pair o p q) n=some (lift e (view (attach d x u))))
    (f : replay A d x k=some y) (g : clip d j y=x) (pos : 0<k) :
    ¬Valid M o z := by
  intro v
  let w := n+x.right.length+k
  rcases horizon v hp hq w with ⟨a,_,t,_,halt⟩|⟨t,_,hit⟩
  · obtain ⟨b,a⟩ := forever h f g pos f u (t+1)
    have reach : run M (pair o p q) (n+(t+1))=some b := by rw [run_add,start];exact a
    obtain ⟨m,_,_⟩ := after (v.stops _) halt reach
    omega
  have lim := Last.limit hit (end_pair _ _ _) (by omega) (end_pair _ _ _)
  have le : n≤t := by unfold w at *;omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨b,a,l,c,s,sz⟩ := phase f g pos u i
  rw [run_add,start] at hit
  change run M (lift e (view (attach d x u))) i=_ at hit
  rw [h.run c] at hit
  exact incompatible v (Option.some.inj hit) (by unfold w;omega) (forever h f g pos s)

def checkAny (A : Machine 18) (p q n : ℕ) (d : Bool) (k j : ℕ) : Bool :=
  match snap A 14 p q n with
  | none => false
  | some x =>
    let a := window x d j
    match replay A d a k with
    | none => false
    | some b => decide (1≤p ∧ 2≤q ∧ 0<k ∧ clip d j b=a)

theorem liftedAny (h : Extends A M e) (ok : checkAny A p q n d k j=true) :
    ¬Valid M (e 14) z := by
  simp only [checkAny] at ok
  split at ok
  · contradiction
  next x hx =>
    split at ok
    · contradiction
    next y hy =>
      obtain ⟨hp,hq,hk,g⟩ := of_decide_eq_true ok
      obtain ⟨u,eq⟩ := initial d j x
      have a : run M (pair (e 14) p q) n=some (lift e (view (attach d (window x d j) u))) :=
        h.run ((correct hx).trans (congrArg some eq))
      exact forbidden h hp hq a hy g hk

theorem soundAny {M : Machine 18} {z : Fin 18} (h : Extends A M id)
    (ok : checkAny A p q n d k j=true) : ¬Valid M 14 z :=
  liftedAny (A:=A) (M:=M) (e:=id) (z:=z) h ok

end Goldbach18.Drift64
#print axioms Goldbach18.Drift64.forbidden
#print axioms Goldbach18.Drift64.liftedAny
#print axioms Goldbach18.Drift64.soundAny
