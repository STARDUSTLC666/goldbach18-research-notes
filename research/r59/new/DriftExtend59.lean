import DriftPath59
/-! Use a simultaneous multiple of the actual cycle displacements. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Drift59
open Seed55 Twin33 Cross48 Strip58
variable {k n D c : ℕ} {M : Machine k} {l h i j : ℤ} {a b : Fin k}
  {x y u v : A k}
namespace Compatible

theorem right (room : Room M c) (p : Line M l h a i b j) (wide : i+↑c+1 ≤ j)
    (many : Compatible M D) :
    Line M l (h+D) a i b (j+D) := by
  obtain ⟨z,u,v,pre,mid,post,bnd⟩ := p.shortLoop room true (.inl ⟨rfl,wide⟩)
  simp at bnd
  obtain ⟨r,piece,tail,forward,_,div⟩ := primitive many mid bnd.1.ne
  have := forward bnd.1
  obtain ⟨m,rfl⟩ := div
  have y := piece.repeatR (d:=(r-u).natAbs) (by omega) m
  exact ((pre.widen (by omega)).join y).join ((tail.join post).shift _ (by omega) le_rfl)

theorem left (room : Room M c) (p : Line M l h a i b j) (wide : j+↑c+1 ≤ i)
    (many : Compatible M D) :
    Line M l (h+D) a (i+D) b j := by
  obtain ⟨z,u,v,pre,mid,post,bnd⟩ := p.shortLoop room false (.inr ⟨rfl,wide⟩)
  simp at bnd
  obtain ⟨r,piece,tail,_,backward,div⟩ := primitive many mid bnd.1.ne.symm
  have := backward bnd.1
  obtain ⟨m,rfl⟩ := div
  have y := piece.repeatL (d:=(r-u).natAbs) (by omega) m
  exact ((pre.shift _ (by omega) le_rfl).join y).join ((tail.join post).widen (by omega))

theorem transfer (room : Room M c) (wide : l+↑c ≤ h) (many : Compatible M D)
    (e : Rel M x u) (outside : Out l h x) (back : Out l h v)
    (p : Line M l h u.q u.p v.q v.p) (same : u.tape=v.tape)
    (c : Solid l h u.tape) :
    Goes M (Seed55.view (expand h D x)) (Seed55.view (expand h D v)) := by
  have g : Line M l (h+D) u.q (u.p+bias h D x.p) v.q (v.p+bias h D v.p) := by
    have := e.distance
    unfold Strip58.Out at outside back
    unfold bias
    split_ifs with y z z
    · simp only [add_zero]
      exact p.widen (by omega)
    · rw [add_zero]
      exact right room p (by omega) many
    · rw [add_zero]
      exact left room p (by omega) many
    exact p.shift _ (by omega) le_rfl
  have middle := g.walk (solidSpread c D)
  apply Goes.trans (show Goes M _ (Seed55.view (moved h D x.p u)) from
    ⟨1,(outsideStep e h D).act_eq⟩)
  unfold expand moved
  rw [←same]
  exact middle

theorem extend (room : Room M c) (wide : l+↑c ≤ h) (many : Compatible M D)
    (w : Dry M l h x y n) (outside : Out l h x) (endOut : Out l h y) :
    Goes M (Seed55.view (expand h D x)) (Seed55.view (expand h D y)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases w with
    | stop => exact Goes.refl _ _
    | next c e r =>
      obtain ⟨m,le,v,o,t,g,p⟩ := r.leave endOut
      exact (transfer room wide many e outside o p g r.first).trans (ih m (by omega) t o)
end Compatible
end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.Compatible.extend
