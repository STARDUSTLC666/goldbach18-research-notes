import Middle42
/-! Binary alternatives for an exact section of the blank trajectory.
Nothing here assumes that the infinite alternative occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace New18.Room.Flow42
open FirstOrder Language Language.presburger
open Rotor34
variable {J : Label} {A : Set ℕ}

def actual : Fence := fun a x => ∃ t, drift fullBlank t=a ∧ run fullStep fullBlank t=x

theorem actual_stable : Stable actual := by
  rintro _ _ ⟨t,rfl,rfl⟩
  exact ⟨t+1,rfl,rfl⟩

lemma actual_start : Start actual := ⟨0,rfl,rfl⟩

theorem actual_safe (f : FullNoRepeat) : Safe actual := by
  intro k y
  obtain ⟨_,_,⟨t,_,rfl⟩,z⟩ := actual_stable.lock y
  exact f t (t+2) (by omega) (by rw [run_add];exact z.1.symm)

theorem finite_actual (g : Between actual J) (f : ¬FullNoRepeat) : (grid J).Finite := by
  have b := mt raw_fresh.mpr f
  push Not at b
  obtain ⟨k,v⟩ := b
  obtain ⟨r,_,z⟩ := broken_before v
  apply (Set.finite_Iic (![3*r+7,3*r+7] : Grid)).subset
  intro x y
  have a : x 0+x 1≤3*r+7 := by
    by_cases n : x 0+x 1=0
    · omega
    obtain ⟨t,l,_⟩ := g.right _ _ (Nat.pos_of_ne_zero n) y
    have c := z.ceiling t
    rw [Mark33.blank_drift] at l
    omega
  intro i
  fin_cases i
  · exact show x 0≤3*r+7 by omega
  exact show x 1≤3*r+7 by omega

def MenuOnRay (A : Set ℕ) (J : Label) :=
  ∃ n, ∃ F : Fin n → Label, (∀ i, A.Definable presburger (grid (F i))) ∧
    ∃ a d, 0<d ∧ ∀ k∈ray a d, ∃ i, Agree J (F i) k

theorem menu_iff (g : Between actual J) : MenuOnRay A J ↔ ¬FullNoRepeat := by
  constructor
  · rintro ⟨_,F,l,a,d,v,r⟩ f
    obtain ⟨u,e,_,w,z⟩ := no_menu F l actual_stable actual_start (actual_safe f) a d v
    have p : u∈ray u e := ⟨0,by simp⟩
    obtain ⟨i,y⟩ := r u (w p)
    exact z _ p J g i y
  intro f
  have d := IsSemilinearSet.of_finite (finite_actual g f)
  exact ⟨1,fun _ => J,fun _ => definable_iff_isSemilinearSet.mpr d,
    0,1,by decide,fun _ _ => ⟨0,fun _ _ _ => Iff.rfl⟩⟩

theorem finite_iff (g : Between actual J) : (grid J).Finite ↔ ¬FullNoRepeat := by
  refine ⟨?_,finite_actual g⟩
  intro y
  apply (menu_iff (A:=∅) g).mp
  exact ⟨1,fun _ => J,fun _ => definable_iff_isSemilinearSet.mpr
    (IsSemilinearSet.of_finite y),0,1,by decide,fun _ _ => ⟨0,fun _ _ _ => Iff.rfl⟩⟩

theorem dichotomy (g : Between actual J) :
    ((grid J).Finite ∧ ¬FullNoRepeat) ∨
    (FullNoRepeat ∧ (∀ A, ¬MenuOnRay A J) ∧
      ∀ w, ∃ l r : ℕ → ℕ, StrictMono l ∧ StrictMono r ∧
        ∀ i j, ∀ x≤w, ∀ y≤w, (J (l i+x) (r j+y) ↔ j≤ i)) := by
  by_cases f : FullNoRepeat
  · exact Or.inr ⟨f,fun _ d => (menu_iff g).mp d f,
      stairs actual_stable g actual_start (actual_safe f)⟩
  exact Or.inl ⟨finite_actual g f,f⟩

theorem physical_P (A : Set ℕ) : MenuOnRay A (atP actual) ↔ ¬FullNoRepeat :=
  menu_iff actual_stable.inP

end New18.Room.Flow42
#print axioms New18.Room.Flow42.actual_safe
#print axioms New18.Room.Flow42.finite_actual
#print axioms New18.Room.Flow42.menu_iff
#print axioms New18.Room.Flow42.dichotomy
#print axioms New18.Room.Flow42.physical_P
