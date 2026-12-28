import DirectedLine58
/-! Insertion by the directional capacity of the one-transitions. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Strip58
open Seed55 Twin33 Cross48
variable {k n D c : ℕ} {M : Machine k} {l h i j : ℤ} {a b : Fin k}
  {x y u v : A k}
namespace Room

theorem right (room : Room M c) (p : Line M l h a i b j) (wide : i+↑c+1 ≤ j)
    (many : ∀ d : ℕ, 0 < d → d ≤ max c 1 → d ∣ D) :
    Line M l (h+D) a i b (j+D) := by
  obtain ⟨z,u,v,pre,mid,post,bnd⟩ := p.shortLoop room true (.inl ⟨rfl,wide⟩)
  simp at bnd
  obtain ⟨m,rfl⟩ := many (v-u).toNat (by omega) (by omega)
  have y := mid.repeatR (d:=(v-u).toNat) (by omega) m
  exact ((pre.widen (by omega)).join y).join (post.shift _ (by omega) le_rfl)

theorem left (room : Room M c) (p : Line M l h a i b j) (wide : j+↑c+1 ≤ i)
    (many : ∀ d : ℕ, 0 < d → d ≤ max c 1 → d ∣ D) :
    Line M l (h+D) a (i+D) b j := by
  obtain ⟨z,u,v,pre,mid,post,bnd⟩ := p.shortLoop room false (.inr ⟨rfl,wide⟩)
  simp at bnd
  obtain ⟨m,rfl⟩ := many (u-v).toNat (by omega) (by omega)
  have y := mid.repeatL (d:=(u-v).toNat) (by omega) m
  exact ((pre.shift _ (by omega) le_rfl).join y).join (post.widen (by omega))

theorem transfer (room : Room M c) (wide : l+↑c ≤ h) (many : ∀ d : ℕ, 0 < d → d ≤ max c 1 → d ∣ D)
    (e : Rel M x u) (outside : Out l h x) (back : Out l h v)
    (p : Line M l h u.q u.p v.q v.p) (same : u.tape=v.tape)
    (c : Solid l h u.tape) :
    Goes M (Seed55.view (expand h D x)) (Seed55.view (expand h D v)) := by
  have g : Line M l (h+D) u.q (u.p+bias h D x.p) v.q (v.p+bias h D v.p) := by
    have := e.distance
    unfold Out at outside back
    unfold bias
    split_ifs with y z z
    · simp only [add_zero]
      exact p.widen (by omega)
    · rw [add_zero]
      exact room.right p (by omega) many
    · rw [add_zero]
      exact room.left p (by omega) many
    exact p.shift _ (by omega) le_rfl
  have middle := g.walk (solidSpread c D)
  apply Goes.trans (show Goes M _ (Seed55.view (moved h D x.p u)) from
    ⟨1,(outsideStep e h D).act_eq⟩)
  unfold expand moved
  rw [←same]
  exact middle

theorem extend (room : Room M c) (wide : l+↑c ≤ h) (many : ∀ d : ℕ, 0 < d → d ≤ max c 1 → d ∣ D)
    (w : Dry M l h x y n) (outside : Out l h x) (endOut : Out l h y) :
    Goes M (Seed55.view (expand h D x)) (Seed55.view (expand h D y)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases w with
    | stop => exact Goes.refl _ _
    | next c e r =>
      obtain ⟨m,le,v,o,t,g,p⟩ := r.leave endOut
      exact (transfer room wide many e outside o p g r.first).trans (ih m (by omega) t o)
end Room
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.Room.extend
