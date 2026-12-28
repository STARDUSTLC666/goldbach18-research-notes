import SeedEnds54
/-! Conditional decisions under positive-time reachability.
Neither the decision nor the specification has to be the first visit. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Split65
open Cross49 Seed54

variable {k p q t d : ℕ} {M : Machine k} {o z : Fin k} {D E : Prop}

def Up (M : Machine k) (o : Fin k) (p q : ℕ) :=
  reaches M (pair o p q) (pair o (p+q) 2)

def Down (M : Machine k) (o : Fin k) (p q : ℕ) :=
  reaches M (pair o p q) (pair o (p-1) (q+1))

def Gate (M : Machine k) (o : Fin k) (p q : ℕ) (D : Prop) :=
  (D → Up M o p q) ∧ (¬D → Down M o p q)

def Good (M : Machine k) (o : Fin k) (p q : ℕ) :=
  Gate M o p q (p.Prime ∧ q.Prime)

/-- Every nonunit can realize at least one of the two moves. We do
not assume it realizes the correct one, nor that they are exclusive. -/
structure Flow (M : Machine k) (o z : Fin k) : Prop where
  next : ∀ p q, 2≤p → 2≤q → Up M o p q ∨ Down M o p q
  units : ∀ q, 2≤q → reaches M (pair o 1 q) (output z (q+1))
  stops : ∀ n, step M (output z n)=none

theorem fromValid (v : Valid M o z) : Flow M o z := by
  refine ⟨?_,v.units,v.stops⟩
  intro p q hp hq
  have f := v.updates p q hp hq
  by_cases b : p.Prime ∧ q.Prime
  · exact .inl (f.1 b)
  exact .inr (f.2 b)

/-- Reaching a terminal output never decreases the input sum. -/
theorem lower (v : Flow M o z) (hp : 1≤p) (hq : 2≤q)
    (r : run M (pair o p q) t=some (output z d)) : p+q≤d := by
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    rcases hp.eq_or_lt with eq|l
    · subst p
      obtain ⟨_,_,f⟩ := v.units q hq
      obtain ⟨_,h,_⟩ := after (v.stops d) r f
      obtain ⟨i,e,g⟩ := after (v.stops _) f r
      rw [show i=0 by omega] at g
      have := Unit51.length_eq (Option.some.inj g)
      omega
    rcases v.next p q l hq with ⟨_,_,f⟩|⟨_,_,f⟩
    · obtain ⟨j,h,g⟩ := after (v.stops d) r f
      have := ih j (by omega) (p:=p+q) (q:=2) (by omega) le_rfl g
      omega
    obtain ⟨j,h,g⟩ := after (v.stops d) r f
    have := ih j (by omega) (p:=p-1) (q:=q+1) (by omega) (by omega) g
    omega

theorem exclusive (v : Flow M o z) (hq : 2≤q)
    (f : ∃ t, run M (pair o (p-1) (q+1)) t=some (output z (p+q))) :
    ¬ (Up M o p q ∧ Down M o p q) := by
  obtain ⟨t,g⟩ := f
  rintro ⟨⟨_,_,r⟩,⟨m,_,s⟩⟩
  have h : run M (pair o p q) (m+t)=some (output z (p+q)) := by
    rw [run_add,s]
    exact g
  obtain ⟨_,_,y⟩ := after (v.stops _) h r
  have := lower v (by omega : 1≤p+q) le_rfl y
  omega

theorem agree (v : Flow M o z) (hq : 2≤q)
    (f : ∃ t, run M (pair o (p-1) (q+1)) t=some (output z (p+q)))
    (a : Gate M o p q D) (b : Gate M o p q E) : D ↔ E := by
  constructor
  · intro h
    by_contra e
    exact exclusive v hq f ⟨a.1 h,b.2 e⟩
  intro h
  by_contra e
  exact exclusive v hq f ⟨b.1 h,a.2 e⟩

theorem atTwo (v : Flow M o z) (hq : 2≤q) (g : Gate M o 2 q D) (u : Good M o 2 q) :
    D ↔ q.Prime := by
  obtain ⟨n,_,r⟩ := v.units (q+1) (by omega)
  rw [show q+1+1=2+q by omega] at r
  exact (agree v hq ⟨n,r⟩ g u).trans (and_iff_right Nat.prime_two)

theorem forced (v : Valid M o z) (hp : 2≤p) (hq : 2≤q)
    (quiet : Quiet (p-1) (q+1)) (g : Gate M o p q D) :
    D ↔ p.Prime ∧ q.Prime := by
  obtain ⟨t,h⟩ := terminal v quiet (by omega) (by omega)
  rw [show p-1+(q+1)=p+q by omega] at h
  exact agree (fromValid v) hq ⟨t,h⟩ g (v.updates p q hp hq)

end Goldbach18.Split65
#print axioms Goldbach18.Split65.fromValid
#print axioms Goldbach18.Split65.lower
#print axioms Goldbach18.Split65.exclusive
#print axioms Goldbach18.Split65.agree
#print axioms Goldbach18.Split65.atTwo
#print axioms Goldbach18.Split65.forced
