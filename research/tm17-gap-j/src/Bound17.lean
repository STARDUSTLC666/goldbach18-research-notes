import Driver17
/-! A time-sensitive certificate for L-goldbach-tm-goldbach17-blank-search.
The first row may be larger than 4 if the boot time pays for the skipped rows. -/
set_option autoImplicit false
namespace TM17.Rows

variable {k : ℕ} {M : Machine k} {C W : ℕ → ℕ → Config k}
  {s base t : ℕ} {x z : Config k}

theorem timedWitness (h : Scan M C W) (r : Reset M C W base)
    (a : Row C s x) (l : base ≤ s) (ev : s%2=0)
    (f : run M x t=some z) (g : step M z=none) :
    ∃ n ≥ s, n%2=0 ∧ ¬Has n ∧ n≤s+2*t := by
  induction t using Nat.strong_induction_on generalizing s x with
  | ind t ih =>
    by_cases ok : Has s
    · obtain ⟨y,e,b⟩ := forward h r a l ev ok
      obtain ⟨j,jt,u⟩ := shortens e f g
      obtain ⟨n,en,v,ne,bd⟩ := ih j jt b (by omega) (by omega) u
      exact ⟨n,by omega,v,ne,by omega⟩
    exact ⟨s,le_rfl,ev,ok,by omega⟩

def Bad (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p+q ≠ n

theorem badIff (n : ℕ) : Bad n ↔ 4≤n ∧ n%2=0 ∧ ¬Has n := by
  unfold Bad
  rw [Nat.even_iff]
  constructor
  · rintro ⟨l,e,h⟩
    refine ⟨l,e,?_⟩
    rintro ⟨p,q,a,b,c⟩
    exact h p q a b c
  rintro ⟨l,e,h⟩
  exact ⟨l,e,fun p q a b c => h ⟨p,q,a,b,c⟩⟩

def HaltAt (M : Machine k) (x : Config k) (t : ℕ) : Prop :=
  ∃ c, run M x t=some c ∧ step M c=none

def BlankSpec (M : Machine k) (start : Fin k) : Prop :=
  ((∃ t, HaltAt M (blank start) t) ↔ (∃ n, Bad n)) ∧
    (∀ t, HaltAt M (blank start) t → ∃ n, Bad n ∧ n≤2*t+4)

theorem timedCriterion (h : Scan M C W) (r : Reset M C W base)
    (lower : 4≤base) (even : base%2=0)
    (past : ∀ n, 4≤n → n<base → n%2=0 → Has n)
    {start : Fin k} {b : ℕ} (boot : run M (blank start) b=some x)
    (budget : base≤2*b+4) (a : Row C base x) : BlankSpec M start := by
  have sound : ∀ i, HaltAt M (blank start) i → ∃ n, Bad n ∧ n≤2*i+4 := by
    rintro i ⟨c,path,stop⟩
    have le : b≤i := by
      by_contra! less
      rw [show b=i+(1+(b-i-1)) by omega,run_add,path] at boot
      change run M c (1+(b-i-1))=some x at boot
      rw [run_add] at boot
      change (step M c).bind _=some x at boot
      rw [stop] at boot
      contradiction
    rw [show i=b+(i-b) by omega,run_add,boot] at path
    have p : run M x (i-b)=some c := path
    obtain ⟨n,l,v,e,u⟩ := timedWitness h r a le_rfl even p stop
    exact ⟨n,(badIff n).mpr ⟨by omega,v,e⟩,by omega⟩
  refine ⟨⟨?_,?_⟩,sound⟩
  · rintro ⟨i,g⟩
    obtain ⟨n,p,_⟩ := sound i g
    exact ⟨n,p⟩
  rintro ⟨n,hn⟩
  obtain ⟨lo,v,bad⟩ := (badIff n).mp hn
  have l : base≤n := by
    by_contra! d
    exact bad (past n lo d v)
  obtain ⟨t,c,p,g⟩ := haltOfFailure h r a le_rfl even l v bad
  refine ⟨b+t,c,?_,g⟩
  rw [run_add,boot]
  exact p

end TM17.Rows
#print axioms TM17.Rows.timedWitness
#print axioms TM17.Rows.badIff
#print axioms TM17.Rows.timedCriterion
