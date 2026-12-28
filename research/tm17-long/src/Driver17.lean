import Row17
/-! A sufficient blank-tape certificate for the halting-equivalence challenge.
    It quantifies only over the first successful decomposition of each sum. -/
set_option autoImplicit false
namespace TM17.Rows

variable {k : ℕ} {M : Machine k} {C W : ℕ → ℕ → Config k} {x : Config k} {s base : ℕ}

/-- Any certified entry into the next row suffices. It need not start at right value 2. -/
def Reset (M : Machine k) (C W : ℕ → ℕ → Config k) (base : ℕ) : Prop :=
  ∀ p q, First p q → base ≤ p+q → (p+q)%2=0 →
    ∃ y, reaches M (W p q) y ∧ Row C (p+q+2) y

theorem arrival (h : Scan M C W) (a : Row C s x)
    {p q : ℕ} (win : First p q) (eq : p+q=s) : reaches M x (W p q) := by
  rcases scan h a with d | ⟨u,v,f,e,r⟩
  · exact (d.1 ⟨p,q,win.1,win.2.1,eq⟩).elim
  obtain ⟨rfl,rfl⟩ := win.same f (eq.trans e.symm)
  exact r

theorem forward (h : Scan M C W) (r : Reset M C W base)
    (a : Row C s x) (l : base ≤ s) (ev : s%2=0) (split : Has s) :
    ∃ y, reaches M x y ∧ Row C (s+2) y := by
  rcases scan h a with d | ⟨p,q,f,e,u⟩
  · exact (d.1 split).elim
  subst s
  obtain ⟨y,g,b⟩ := r p q f l ev
  exact ⟨y,u.trans g,b⟩

/-- If the machine stops, each successful row consumes strictly positive time. -/
theorem witness (h : Scan M C W) (r : Reset M C W base)
    (a : Row C s x) (l : base≤s) (ev : s%2=0) (d : Halt M x) :
    ∃ n ≥ s, n%2=0 ∧ ¬Has n := by
  obtain ⟨t,z,f,g⟩ := d
  induction t using Nat.strong_induction_on generalizing s x with
  | ind t ih =>
    by_cases ok : Has s
    · obtain ⟨y,e,b⟩ := forward h r a l ev ok
      obtain ⟨j,jt,u⟩ := shortens e f g
      obtain ⟨n,en,v,ne⟩ := ih j jt b (by omega) (by omega) u
      exact ⟨n,by omega,v,ne⟩
    exact ⟨s,le_rfl,ev,ok⟩

theorem haltOfFailure (h : Scan M C W) (r : Reset M C W base) {s : ℕ} {x : Config k}
    (a : Row C s x) (l : base≤s) (ev : s%2=0) {n : ℕ}
    (bound : s≤n) (even : n%2=0) (bad : ¬Has n) : Halt M x := by
  by_cases ok : Has s
  · have ne : s ≠ n := by intro e; exact bad (e ▸ ok)
    obtain ⟨y,e,b⟩ := forward h r a l ev ok
    exact back e (haltOfFailure h r b (by omega) (by omega) (by omega) even bad)
  rcases scan h a with d | ⟨p,q,f,e,_⟩
  · exact d.2
  exact (ok ⟨p,q,f.1,f.2.1,e⟩).elim
termination_by n-s
decreasing_by omega

theorem criterion (h : Scan M C W) (r : Reset M C W base)
    (lower : 4≤base) (even : base%2=0)
    (past : ∀ n, 4≤n → n<base → n%2=0 → Has n)
    {z : Fin k} (boot : reaches M (blank z) x) (a : Row C base x) :
    Halt M (blank z) ↔ Failure := by
  constructor
  · rintro ⟨t,y,f,g⟩
    obtain ⟨j,_,u⟩ := shortens boot f g
    obtain ⟨n,l,e,b⟩ := witness h r a le_rfl even ⟨j,y,u,g⟩
    exact ⟨n,by omega,e,b⟩
  rintro ⟨n,lo,v,bad⟩
  have l : base≤n := by
    by_contra! d
    exact bad (past n lo d v)
  exact back boot (haltOfFailure h r a le_rfl even l v bad)

end TM17.Rows
#print axioms TM17.Rows.arrival
#print axioms TM17.Rows.witness
#print axioms TM17.Rows.haltOfFailure
#print axioms TM17.Rows.criterion
