import SeedParallel59
/-! Constraints on physical transition cells from the shapes of
the boot word and the unit output. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed59
open Twin33 Seed54 Cross49 Rise56
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}

def Symbol (M : Machine k) (w d : Bool) := ∃ s b t, act M s b = some (w,d,t)

lemma no_right_one (bad : ¬ Symbol M true true) (g : run M x n=some y)
    (left : ∀ i : ℤ, i < 0 → x.2 i=false) : ∀ i : ℤ, i < 0 → y.2 i=false := by
  induction n generalizing x with
  | zero => cases Option.some.inj g; exact left
  | succ n ih =>
    obtain ⟨w,d,s,e,f⟩ := Twin33.peel g
    apply ih f
    intro i hi
    simp only [move]
    split
    · rename_i h
      cases d
      · simp only [dir,Bool.false_eq_true,↓reduceIte] at h
        omega
      cases w
      · rfl
      exact (bad ⟨_,_,_,e⟩).elim
    exact left _ (by have := dir_bound d;omega)

lemma no_left_one (bad : ¬ Symbol M true false) (g : run M x n=some y)
    (right : ∀ i : ℤ, 0 < i → x.2 i=false) : ∀ i : ℤ, 0 < i → y.2 i=false := by
  induction n generalizing x with
  | zero => cases Option.some.inj g; exact right
  | succ n ih =>
    obtain ⟨w,d,s,e,f⟩ := Twin33.peel g
    apply ih f
    intro i hi
    simp only [move]
    split
    · rename_i h
      cases d
      · cases w
        · rfl
        exact (bad ⟨_,_,_,e⟩).elim
      simp only [dir,↓reduceIte] at h
      omega
    exact right _ (by have := dir_bound d;omega)

lemma no_left_zero (bad : ¬ Symbol M false false) (g : run M x n=some y)
    (right : ∀ i j : ℤ, 0 < i → i < j → x.2 i=false → x.2 j=false) :
    ∀ i j : ℤ, 0 < i → i < j → y.2 i=false → y.2 j=false := by
  induction n generalizing x with
  | zero => cases Option.some.inj g; exact right
  | succ n ih =>
    obtain ⟨w,d,s,e,f⟩ := Twin33.peel g
    apply ih f
    intro i j hi hj zero
    have := dir_bound d
    simp only [move,ite_eq_right (show j+dir d≠0 by omega)] at zero ⊢
    split at zero
    · rename_i h
      subst w
      cases d
      · exact (bad ⟨_,_,_,e⟩).elim
      simp only [dir,↓reduceIte] at h
      omega
    exact right _ _ (by omega) (by omega) zero

theorem three {s : Fin k} (h : Spec M s o z) :
    Symbol M false false ∧ Symbol M true false ∧ Symbol M true true := by
  obtain ⟨_,_,boot⟩ := h.boot
  obtain ⟨_,_,out⟩ := h.boundary 2 le_rfl
  refine ⟨?_,?_,?_⟩
  · by_contra neg
    exact (show true ≠ false by decide)
      (no_left_zero neg boot (fun _ _ _ _ _ => rfl) 3 4 (by decide) (by decide) rfl)
  · by_contra neg
    exact (show true ≠ false by decide) (no_left_one neg boot (fun _ _ => rfl) 1 (by decide))
  by_contra neg
  have e := no_right_one neg out (fun _ u => pair_neg _ _ _ u) (-1) (by decide)
  simp [output] at e

end Goldbach18.Seed59
#print axioms Goldbach18.Seed59.three

