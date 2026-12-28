import Layout56
/-! Invert the parametrization from the answers alone. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Goldbach18.Wire56
open Port56 Port56Tail
variable {x : Raw}

theorem unique : Function.Injective wire := by
  intro a b e
  have eq : rename a.1=rename b.1 := by
    ext i : 1
    rw [←visit,←visit,e]
  have first : a.1=b.1 :=
    (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective eq)).2
  have z : a.2.1=b.2.1 := by
    have u := last a
    rw [e,last,eq] at u
    have v := (rename b.1).injective u
    exact (show ∀ i j, dest j=dest i → i=j by decide +kernel) _ _ v
  have flags : a.2.2=b.2.2 := by
    funext i
    have u := label a (dest i)
    rw [e,eq,label,paint_at,paint_at] at u
    exact (show ∀ i j, exitCode j=exitCode i → i=j by decide) _ _ u
  exact Prod.ext first (Prod.ext z flags)

theorem permute (h : Nine (plug x)) :
    ∃ p : Perm6, ∀ i : I, rename p i=path x i.val := by
  let r (i : I) := path x i.val
  have f : Function.Injective r := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · have := (collide (read x) h lt (by omega) e).1
      omega
    · exact Fin.ext eq
    have := (collide (read x) h gt (by omega) e.symm).1
    omega
  let g : Equiv.Perm I := Equiv.ofBijective r ((Finite.injective_iff_bijective).mp f)
  obtain ⟨⟨z,p⟩,u⟩ := Equiv.Perm.decomposeFin.symm.surjective g
  have e : z=0 := by
    rw [←Equiv.Perm.decomposeFin_symm_apply_zero z p,u]
    rfl
  subst z
  exact ⟨p,fun i => congrArg (fun σ : Equiv.Perm I => σ i) u⟩

theorem destination (h : Nine (plug x)) : ∃ z : Z, path x (dest z).val=path x 7 := by
  rcases (lock (read x) le_rfl h).2 with a|a|a
  · exact ⟨0,a⟩
  · exact ⟨1,a⟩
  exact ⟨2,a⟩

theorem exits (h : Nine (plug x)) : ∃ b : Flags, ∀ i : I, x.2 (path x i.val)=paint b i := by
  have line (i : I) : x.2 (path x i.val)=0 ↔
      i.val=0 ∨ i.val=1 ∨ i.val=3 ∨ i.val=5 := by
    have u := base (read x) h i.isLt
    change decide (x.2 (path x i.val)=0)=true ↔ _ at u
    simpa using u
  let b : Flags := fun z => decide (x.2 (path x (dest z).val)=1)
  have ne (z : Z) : x.2 (path x (dest z).val)≠0 := by
    rw [Ne,line]
    fin_cases z <;> decide
  have m (z : Z) : x.2 (path x (dest z).val)=paint b (dest z) := by
    rw [paint_at]
    exact (show ∀ a : Z, a≠0 → a=exitCode (decide (a=1)) by decide) _ (ne z)
  refine ⟨b,?_⟩
  intro i
  rcases (show ∀ j : I, (j.val=0 ∨ j.val=1 ∨ j.val=3 ∨ j.val=5) ∨ ∃ z, j=dest z by
    decide +kernel) i with yes|⟨z,rfl⟩
  · exact ((line i).mpr yes).trans (((paint_zero b i).mpr yes).symm)
  exact m z

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.unique
#print axioms Goldbach18.Wire56.permute
#print axioms Goldbach18.Wire56.exits
