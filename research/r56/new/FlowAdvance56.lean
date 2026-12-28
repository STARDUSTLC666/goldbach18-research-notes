import FlowPair56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Rise56
open Cross49 Seed54
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b t i j : ℕ} {x y d : Config k}

theorem advance (v : Cross49.Valid M o z) (ha : 2≤a) (w : ℕ) :
    (∃ t l, l≤a+2*w ∧ run M (pair o a 2) t=some (output z l)) ∨
      (∃ t, run M (pair o a 2) t=some (pair o (a+2*w) 2)) := by
  cases w with
  | zero => exact .inr ⟨0,rfl⟩
  | succ w =>
    rcases horizon v (show 1≤a by omega) (show 2≤2 by omega) w with ⟨d,u,t,_,g⟩|⟨t,_,g⟩
    · exact .inl ⟨t,a+2+2*d,by omega,g⟩
    exact .inr ⟨t,by rw [show a+2*(w+1)=a+2+2*w by omega];exact g⟩

/-- The alternatives in advance are disjoint. The row reached by time
t has total a+2*w+2, so no earlier qualifying output can coexist. -/
theorem exclusive (v : Valid M o z) (ha : 2≤a) (w : ℕ)
    (u : run M (pair o a 2) t=some (pair o (a+2*w) 2))
    (d : run M (pair o a 2) i=some (output z b)) : a+2*w+2 ≤ b := by
  obtain ⟨_,_,q⟩ := after (v.stops _) d u
  obtain ⟨_,e⟩ := finish v (a+2*w) 2 (by omega) le_rfl q (v.stops _)
  have := Unit51.length_eq e
  omega

theorem checkpoint (v : Valid M o z) (ha : 2≤a) (w : ℕ) :
    (∃! t, run M (pair o a 2) t=some (pair o (a+2*w) 2)) ↔
    ¬∃ t l, l≤a+2*w ∧ run M (pair o a 2) t=some (output z l) := by
  constructor
  · rintro ⟨_,d,_⟩ ⟨_,_,le,g⟩
    have := exclusive v ha w d g
    omega
  intro h
  obtain ⟨t,d⟩ := (advance v ha w).resolve_left h
  exact ⟨_,d,fun _ g => unique_time v (by omega) le_rfl g d⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.advance
#print axioms Goldbach18.Rise56.exclusive
#print axioms Goldbach18.Rise56.checkpoint
