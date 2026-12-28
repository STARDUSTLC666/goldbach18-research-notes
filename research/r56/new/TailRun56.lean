import TailStop56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {p q a b t i j : ℕ} {P : ℕ → Prop}

/-- Every total ≥14 is accepted already with one of three small
witnesses.  The formula also covers odd totals, independently of boot. -/
theorem decomposition_B (n : ℕ) (large : 14≤n) :
    ∃ a, (a=2 ∨ a=3 ∨ a=7) ∧ B a ∧ B (n-a) := by
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with c|c|c
  · exact ⟨2,.inl rfl,.inl rfl,by unfold B;omega⟩
  · exact ⟨3,.inr (.inl rfl),.inr (.inl rfl),by unfold B;omega⟩
  exact ⟨7,.inr (.inr rfl),by unfold B;omega,by unfold B;omega⟩

theorem pass_B (h : Test f B) (hp : 7≤p) (hq : 2≤q) (large : 14≤p+q) :
    grows f p q := by
  obtain ⟨a,e,u,v⟩ := decomposition_B _ large
  exact h.find _ _ _ (by omega) hq (by omega) (by omega) u v

theorem rows_B (h : Test f B) (i : ℕ) :
    reaches (board f) (blank 5) (pair 14 (14+2*i) 2) := by
  induction i with
  | zero => exact to14 h (fun _ => F_B)
  | succ i ih =>
    rw [show 14+2*(i+1)=14+2*i+2 by omega]
    exact ih.trans (pass_B h (by omega) le_rfl (by omega))

theorem late_B (h : Test f B) (i : ℕ) :
    ∃ t, i<t ∧ run (board f) (blank 5) t=some (pair 14 (14+2*i) 2) := by
  obtain ⟨t,_,g⟩ := rows_B h i
  refine ⟨t,?_,g⟩
  by_contra! e
  have w := Twin33.growth g 0 le_rfl (fun _ _ => rfl)
    ((↑(14+2*i:ℕ):ℤ)+(2:ℕ)+2) (by omega)
  rw [Twin33.pair_tail] at w
  contradiction

theorem forever_B (h : Test f B) (n : ℕ) :
    run (board f) (blank 5) n ≠ none := by
  intro e
  obtain ⟨t,a,g⟩ := late_B h n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a.le
  rw [run_add,e] at g
  contradiction

/-- If a state-and-tape configuration repeats then all first visits
on the orbit are strictly before the second occurrence. -/
lemma shorter {M : Machine 18} {x y z : Config 18}
    (g : run M x i=some y) (u : run M x j=some y) (lt : i<j)
    (w : run M x t=some z) (le : j≤t) : ∃ r<t, run M x r=some z := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add,u] at w
  exact ⟨i+a,by omega,by rw [run_add,g];exact w⟩

lemma distinct_B (h : Test f B) (lt : i<j) :
    run (board f) (blank 5) i ≠ run (board f) (blank 5) j := by
  classical
  intro eq
  obtain ⟨t,_,g⟩ := rows_B h j
  have path : ∃ m, run (board f) (blank 5) m=some (pair 14 (14+2*j) 2) := ⟨t,g⟩
  have v := Nat.find_spec path
  have hi : j ≤ Nat.find path := by
    by_contra! e
    have w := Twin33.growth v 0 le_rfl (fun _ _ => rfl)
      ((↑(14+2*j:ℕ):ℤ)+(2:ℕ)+2) (by omega)
    rw [Twin33.pair_tail] at w
    contradiction
  obtain ⟨y,b⟩ := Option.ne_none_iff_exists'.mp (forever_B h j)
  obtain ⟨r,e,w⟩ := shorter (eq.trans b) b lt v hi
  exact e.not_ge (Nat.find_min' path w)

theorem injective_B (h : Test f B) :
    Function.Injective (run (board f) (blank 5)) := by
  intro i j e
  exact le_antisymm (le_of_not_gt fun v => distinct_B h v e.symm)
    (le_of_not_gt fun v => distinct_B h v e)

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.decomposition_B
#print axioms Goldbach18.Port56Tail.pass_B
#print axioms Goldbach18.Port56Tail.rows_B
#print axioms Goldbach18.Port56Tail.late_B
#print axioms Goldbach18.Port56Tail.forever_B
#print axioms Goldbach18.Port56Tail.distinct_B
#print axioms Goldbach18.Port56Tail.injective_B
