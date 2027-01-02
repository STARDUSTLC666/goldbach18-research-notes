import MapForever
/-! Every host machine passing the 192-step blank test inherits
the exact counterexample stream, regardless of its extra states. -/
set_option autoImplicit false
namespace QuickMap
open ZeroStart QuickStream
variable {σ : Type} {p : Rules σ} {f : Q16 → σ} {k : ℕ}

def observed (p : Rules σ) (f : Q16 → σ) (t : ℕ) (tape : Int → Bool) : Prop :=
  iter (physicalStep p) (view f start) t=some (f 12,tape)

variable (a : Track p f k) (h : 192≤k) (blank : ∀ x, a.tape 0 x=false)
include a h blank
theorem entire (t : ℕ) (tape : Int → Bool) :
    observed p f t tape ↔ trace t=(12,tape) := by
  obtain ⟨z,_,e,_,u⟩ := forever a h blank t
  have inj := (rigidity a (by omega)).1
  unfold observed
  rw [e,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨m,rfl⟩
    exact Prod.ext (inj m) (u (inj m)).symm
  · intro b
    exact ⟨congrArg f (congrArg Prod.fst b), (u (congrArg Prod.fst b)).trans (congrArg Prod.snd b)⟩

theorem sensor :
    (∃ t z, observed p f t z ∧ z 0=false ∧ z 1=false) ↔ ∃ n, BadEven n := by
  rw [←signals]
  simp_rw [entire a h blank]
  constructor
  · rintro ⟨t,z,e,b,c⟩
    refine ⟨t,?_⟩
    rw [e]
    exact ⟨rfl,b,c⟩
  · rintro ⟨t,m,b,c⟩
    exact ⟨t,_,Prod.ext m rfl,b,c⟩

theorem uniform (n : ℕ) (big : 4≤n) :
    BadEven n ↔ ∃! t, observed p f t (QuickStream.output n).2 := by
  unfold ExistsUnique
  simp_rw [entire a h blank]
  exact exactly n big

theorem speed {n t : ℕ} (big : 4≤n) (e : observed p f t (QuickStream.output n).2) :
    BadEven n ∧ (n+1)^2+301 ≤ 2*t ∧ n ≤ 2*t+4 :=
  sound big ((entire a h blank _ _).mp e)

end QuickMap
#print axioms QuickMap.sensor
#print axioms QuickMap.uniform
#print axioms QuickMap.speed
