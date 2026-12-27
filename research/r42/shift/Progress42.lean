import Exit41
import TwinBoundary
/-! Consequences of the behavior challenge for a legal pair.
No upper bound on the duration of an update is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Goldbach18.Mirror42
variable {k : ℕ} {M : Machine k} {a e z : Fin k}
variable {p q : ℕ} {c d : Config k}

def Finishes (M : Machine k) (c : Config k) : Prop :=
  ∃ d, reaches M c d ∧ step M d = none

theorem beforeFinish (r : reaches M c d) (h : Finishes M d) : Finishes M c := by
  obtain ⟨x,f,t⟩ := h
  exact ⟨x,r.trans f,t⟩

theorem advance (spec : Spec M a e z) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    Finishes M (pair e p q) ∨ reaches M (pair e p q) (pair e (p+q) 2) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases zero : p=0
    · subst p
      exact .inl ⟨_,spec.boundary q hq,spec.halt _⟩
    have f := spec.rules (p+1) q (by omega) hq
    by_cases ok : (p+1).Prime ∧ q.Prime
    · exact .inr (f.1 ok)
    have r : reaches M (pair e (p+1) q) (pair e p (q+1)) := f.2 ok
    rcases ih (q := q+1) (by omega) (by omega) with h|h
    · exact .inl (beforeFinish r h)
    · rw [show p+1+q=p+(q+1) by omega]
      exact .inr (r.trans h)

theorem progress (spec : Spec M a e z) (hp : 1 ≤ p) (hq : 2 ≤ q) (m : ℕ) :
    Finishes M (pair e p q) ∨ reaches M (pair e p q) (pair e (p+q+2*m) 2) := by
  induction m with
  | zero => simpa using advance spec hp hq
  | succ m ih =>
    rcases ih with h|h
    · exact .inl h
    rcases advance (p := p+q+2*m) (q := 2) spec (by omega) le_rfl with f|f
    · exact .inl (beforeFinish h f)
    · rw [show p+q+2*(m+1)=p+q+2*m+2 by omega]
      exact .inr (h.trans f)

theorem shorten {t n : ℕ} (pos : 0 < n) (same : run M c (t+n) = run M c t) (m : ℕ) :
    ∃ r, r < t+n ∧ run M c r = run M c m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases lt : m < t+n
    · exact ⟨m,lt,rfl⟩
    obtain ⟨r,lr,e⟩ := ih (t+(m-(t+n))) (by omega)
    refine ⟨r,lr,e.trans ?_⟩
    have h : run M c (t+(m-(t+n))) = run M c (t+n+(m-(t+n))) := by
      rw [run_add,run_add M c (t+n),same]
    rwa [show t+n+(m-(t+n))=m by omega] at h

theorem pump {t n : ℕ} (h : run M c t = some d)
    (g : run M c (t+n) = some d) (m : ℕ) : run M c (t+n*m) = some d := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,run_add,ih]
    rw [run_add,h] at g
    exact g

theorem no_repeat (spec : Spec M a e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    {t n : ℕ} (pos : 0 < n) (h : run M (pair e p q) t = some d)
    (g : run M (pair e p q) (t+n) = some d) : False := by
  rcases progress spec hp hq (t+n) with halt | ⟨u,_,later⟩
  · obtain ⟨x,⟨r,_,hit⟩,stop⟩ := halt
    have big : r < t+n*(r+1) := by
      have := Nat.mul_le_mul_right (r+1) pos
      omega
    have clash := Mirror41.past_halt hit stop big
    rw [pump h g (r+1)] at clash
    contradiction
  obtain ⟨r,lr,eq⟩ := shorten pos (g.trans h.symm) u
  have limited := Twin33.growth (eq.trans later) ((p:ℤ)+q+2) (by omega)
    (by intro i hi; apply decide_eq_false; omega)
  have clash := limited ((↑(p+q+2*(t+n)) : ℤ) + ↑(2:ℕ) + 2) (by omega)
  rw [Twin33.pair_tail] at clash
  contradiction

theorem no_back (spec : Spec M a e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : reaches M (pair e p q) d) (g : reaches M d (pair e p q)) : False := by
  obtain ⟨n,hn,r⟩ := h.trans g
  exact no_repeat spec hp hq (t := 0) (d := pair e p q) hn rfl
    (by simpa using r)

theorem no_eight (spec : Spec M a e z) :
    ¬reaches M (pair e 8 2) (pair e 2 2) := by
  intro g
  have r : reaches M (pair e 2 2) (pair e 8 2) := by
    refine ((spec.rules 2 2 le_rfl le_rfl).1 (by decide)).trans ?_
    refine ((spec.rules 4 2 (by decide) le_rfl).2 (by decide)).trans ?_
    refine ((spec.rules 3 3 (by decide) (by decide)).1 (by decide)).trans ?_
    refine ((spec.rules 6 2 (by decide) le_rfl).2 (by decide)).trans ?_
    exact (spec.rules 5 3 (by decide) (by decide)).1 (by decide)
  exact no_back spec (by decide) le_rfl r g

end Goldbach18.Mirror42
#print axioms Goldbach18.Mirror42.progress
#print axioms Goldbach18.Mirror42.no_repeat
#print axioms Goldbach18.Mirror42.no_eight
