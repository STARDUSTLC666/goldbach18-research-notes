import FlowAdvance56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Rise56
open Cross49 Seed54
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b t i j : ℕ} {x y d : Config k}

variable {R S B W : ℕ}

/-- An obligatory initial chain quantified by the actual time for each
ordinary decrement.  The zero-step case includes the original slot. -/
theorem delay (v : Valid M o z) (hp : B+1≤p) (hq : 2≤q)
    (old : ∀ i, i<B → ¬((p-i).Prime ∧ (q+i).Prime))
    (low : W≤2*(p-B)+2) :
    ∃ t, W*B≤t ∧ run M (pair o p q) t=some (pair o (p-B) (q+B)) := by
  induction B generalizing p q with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ B ih =>
    have bad := old 0 (by omega)
    rw [Nat.sub_zero,Nat.add_zero] at bad
    obtain ⟨t,_,g⟩ := (v.updates p q (by omega) hq).2 bad
    have cost := changed g (by omega) (by omega)
    have tail (i : ℕ) (h : i<B) : ¬((p-1-i).Prime ∧ (q+1+i).Prime) := by
      rw [show p-1-i=p-(i+1) by omega,show q+1+i=q+(i+1) by omega]
      exact old _ (by omega)
    obtain ⟨s,u,w⟩ := ih (p:=p-1) (q:=q+1) (by omega) (by omega) tail (by omega)
    refine ⟨t+s,by rw [Nat.mul_succ];omega,?_⟩
    rw [run_add,g,show p-(B+1)=p-1-B by omega,show q+(B+1)=q+1+B by omega]
    exact w

theorem to_pair (v : Cross49.Valid M o z) (hr : 1≤R) (hs : 2≤S)
    (quiet : ∀ i, 2 ≤ i → i < S → ¬(R+S-i).Prime) :
    ∃ t, run M (pair o (R+S-2) 2) t=some (pair o R S) := by
  have bad (i : ℕ) (h : i < S-2) : ¬((R+S-2-i).Prime ∧ (2+i).Prime) := by
    rintro ⟨u,_⟩
    exact quiet (2+i) (by omega) (by omega) (by rwa [show R+S-(2+i)=R+S-2-i by omega])
  obtain ⟨t,_,g⟩ := delay v (by omega) le_rfl bad (W:=0) (by omega)
  rw [show R+S-2-(S-2)=R by omega,show 2+(S-2)=S by omega] at g
  exact ⟨t,g⟩

/-- The transfer assumption is on one path from x. The independent
arrival of the same row's head from x forces its ordinary descent. -/
theorem recapture (v : Valid M o z) (hr : 1≤R) (hs : 2≤S)
    (extra : (∀ i, 2 ≤ i → i < S → ¬(R+S-i).Prime) ∨ Seed54.Quiet R S)
    (g : run M x i=some (pair o R S))
    (u : run M x j=some (pair o (R+S-2) 2)) :
    ∃ t, run M (pair o (R+S-2) 2) t=some (pair o R S) := by
  rcases extra with s|s
  · exact to_pair v hr hs s
  obtain ⟨t,h⟩ := terminal v s hr hs
  have all : run M x (i+t)=some (output z (R+S)) := by rw [run_add,g];exact h
  obtain ⟨j0,_,e⟩ := after (v.stops _) all u
  have d : R+S-2+2=R+S := by omega
  have out : run M (pair o (R+S-2) 2) j0=some (output z (R+S-2+2)) := by
    rw [d]
    exact e
  exact Seed54.down v (must_quiet v (by omega) le_rfl out) le_rfl hr (by omega) d

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.delay
#print axioms Goldbach18.Rise56.to_pair
#print axioms Goldbach18.Rise56.recapture
