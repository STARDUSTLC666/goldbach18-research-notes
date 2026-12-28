import SeedBlank58
/-! A dichotomy from the blank tape. A long halt has to contain
the whole earlier checkpoint even when startup is not primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed58
open Seed57 Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m l : ℕ} {s : Fin k}

theorem choices (h : Spec M s o z) (m : ℕ) :
    (∃ i b, b ≤ 2+4*m ∧ run M (Goldbach18.blank s) i = some (output z b)) ∨
      (∃ t, run M (Goldbach18.blank s) t = some (pair o (2+4*m) 2)) := by
  obtain ⟨t,_,g⟩ := h.boot
  rcases advance (valid h) (a:=2) le_rfl (2*m) with ⟨i,b,le,r⟩|⟨i,r⟩
  · exact .inl ⟨t+i,b,by omega,by rw [run_add,g];exact r⟩
  rw [show 2+2*(2*m)=2+4*m by omega] at r
  exact .inr ⟨t+i,by rw [run_add,g];exact r⟩

theorem must_pass (h : Spec M s o z) (big : 2+4*m < l)
    (hit : run M (Goldbach18.blank s) n=some (output z l)) :
    ∃ t ≤ n, run M (Goldbach18.blank s) t=some (pair o (2+4*m) 2) := by
  rcases choices h m with ⟨i,b,le,g⟩|⟨t,g⟩
  · have := (same (valid h) hit g).2
    omega
  obtain ⟨_,e,_⟩ := after (h.halt _) hit g
  exact ⟨t,by omega,g⟩

theorem finite_output (h : Spec M s o z) (hm : 0 < m) (le : b ≤ m) (big : 2+4*m < l)
    (hit : run M (Goldbach18.blank s) n=some (output z l)) :
    (m-(2+4*m).primeCounting*(b+1).primeCounting)*((2+2*m)*b) ≤ n := by
  obtain ⟨_,u,g⟩ := must_pass h big hit
  exact (finite_prefix h hm le g).trans u

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.choices
#print axioms Goldbach18.Seed58.must_pass
#print axioms Goldbach18.Seed58.finite_output

