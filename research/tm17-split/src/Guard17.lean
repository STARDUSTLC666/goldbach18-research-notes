import Tape68
/-! Check every intermediate configuration while replaying a finite segment.
The excluded target is a configuration of the entire infinite tape. -/
set_option autoImplicit false
namespace TM17.Guard

variable {k : ℕ} {M : Machine k}
  {x y z : Tape k} {w : Config k} {m n : ℕ}

structure Cert (M : Machine k) (w : Config k) (n : ℕ) (x y : Tape k) : Prop where
  dest : run M (view x) n = some (view y)
  avoid : ∀ t < n, run M (view x) t ≠ some w

theorem Cert.add (a : Cert M w m x y) (b : Cert M w n y z) : Cert M w (m+n) x z := by
  constructor
  · rw [run_add,a.dest]
    exact b.dest
  intro t lt
  by_cases early : t < m
  · exact a.avoid t early
  rw [show t=m+(t-m) by omega,run_add,a.dest]
  exact b.avoid (t-m) (by omega)

theorem Cert.never (a : Cert M w n x z) (stop : step M (view z) = none)
    (last : view z ≠ w) (t : ℕ) : run M (view x) t ≠ some w := by
  by_cases h : t<n
  · exact a.avoid _ h
  by_cases eq : t=n
  · rw [eq,a.dest]
    exact fun k => last (Option.some.inj k)
  rw [show t=n+(1+(t-n-1)) by omega,run_add,a.dest]
  change run M (view z) (1+(t-n-1)) ≠ some w
  rw [run_add]
  change (step M (view z)).bind (fun u => run M u (t-n-1)) ≠ some w
  rw [stop]
  exact nofun

end TM17.Guard
#print axioms TM17.Guard.Cert.add
#print axioms TM17.Guard.Cert.never
