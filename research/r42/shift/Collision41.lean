import Exit41
/-! Deterministic obstruction to two extra returns. Neither return is
assumed to be a first return. It is immaterial what the state table is. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Mirror41
variable {k : ℕ} {M : Machine k} {start e z : Fin k}

private theorem down (s : Spec M start e z) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : ¬ (a.Prime ∧ b.Prime)) :
    reaches M (pair e a b) (pair e (a-1) (b+1)) := (s.rules a b ha hb).2 h

private theorem reset (s : Spec M start e z) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.Prime ∧ b.Prime) :
    reaches M (pair e a b) (pair e (a+b) 2) := (s.rules a b ha hb).1 h

theorem collision (s : Spec M start e z)
    (first : reaches M (pair e 5 3) (pair e 8 3))
    (second : reaches M (pair e 11 3) (pair e 14 3)) : False := by
  have via8 : reaches M (pair e 8 3) (output z 11) := by
    refine (down s 8 3 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 7 4 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 6 5 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 5 6 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 4 7 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 3 8 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 2 9 (by decide) (by decide) (by decide)).trans ?_
    exact s.boundary 10 (by decide)
  have via14 : reaches M (pair e 14 3) (output z 17) := by
    refine (down s 14 3 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 13 4 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 12 5 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 11 6 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 10 7 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 9 8 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 8 9 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 7 10 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 6 11 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 5 12 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 4 13 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 3 14 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 2 15 (by decide) (by decide) (by decide)).trans ?_
    exact s.boundary 16 (by decide)
  have across : reaches M (pair e 5 3) (pair e 11 3) := by
    refine (reset s 5 3 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 8 2 (by decide) (by decide) (by decide)).trans ?_
    refine (reset s 7 3 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 10 2 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 9 3 (by decide) (by decide) (by decide)).trans ?_
    refine (down s 8 4 (by decide) (by decide) (by decide)).trans ?_
    refine (reset s 7 5 (by decide) (by decide) (by decide)).trans ?_
    exact down s 12 2 (by decide) (by decide) (by decide)
  have clash := same_halt (first.trans via8) (across.trans (second.trans via14))
    (s.halt _) (s.halt _)
  have h : false = true := congrArg (fun c : Config k => c.2 12) clash
  contradiction

end Goldbach18.Mirror41
#print axioms Goldbach18.Mirror41.collision
