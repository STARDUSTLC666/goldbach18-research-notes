import Progress42
/-! In any implementation of the halting specification, the all-zero run
also has no repeated live configuration, including during boot. -/
set_option autoImplicit false
namespace Goldbach18.Mirror42
variable {k : ℕ} {M : Machine k} {a e z : Fin k}
variable {p q : ℕ} {c d : Config k}

theorem runs_forever {t n : ℕ} (pos : 0 < n)
    (h : run M c t = some d) (g : run M c (t+n) = some d)
    (u : ℕ) : ∃ x, run M c u = some x := by
  have f := pump h g u
  have eq : t+n*u = u+(t+n*u-u) := by
    have := Nat.mul_le_mul_right u pos
    omega
  rw [eq, run_add] at f
  obtain ⟨x,r,_⟩ := Option.bind_eq_some_iff.mp f
  exact ⟨x,r⟩

theorem before_pair (spec : Spec M a e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (arrive : reaches M c (pair e p q))
    {t n : ℕ} (pos : 0 < n) (h : run M c t = some d)
    (g : run M c (t+n) = some d) : False := by
  obtain ⟨u,_,step⟩ := arrive
  obtain ⟨x,atx⟩ := runs_forever pos h g (u+t)
  have later : run M c (u+(t+n)) = some x := by
    rw [Nat.add_comm u,run_add,g]
    rw [Nat.add_comm u,run_add,h] at atx
    exact atx
  rw [run_add,step] at atx later
  exact no_repeat spec hp hq (t := t) (d := x) pos atx later

theorem blank_no_repeat (spec : Spec M a e z)
    {t n : ℕ} (pos : 0 < n) (h : run M (blank a) t = some d)
    (g : run M (blank a) (t+n) = some d) : False :=
  before_pair spec (by decide : 1 ≤ 2) le_rfl spec.boot pos h g

end Goldbach18.Mirror42
#print axioms Goldbach18.Mirror42.before_pair
#print axioms Goldbach18.Mirror42.blank_no_repeat
