import RecoverStop
/-! The table with Q0 undefined halts on either E1 or Q0. The outlet is
uniquely determined by the existence of a protected decomposition. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace TM17.Recover
variable (l r : Bits) {n : ℕ}
abbrev rowTable := table none

def HaltsIn (s : ℕ) (state : Fin 17) : Prop :=
  ∃ t z, run rowTable (view (beginRow l r s)) t = some z ∧
    step rowTable z = none ∧ z.1=state

theorem unique {x y : Config 17} {a b : ℕ}
    (f : run rowTable (view (beginRow l r n)) a=some x) (g : step rowTable x=none)
    (h : run rowTable (view (beginRow l r n)) b=some y) (j : step rowTable y=none) :
    a=b ∧ x=y := by
  have early {z w : Config 17} {t u : ℕ}
      (f : run rowTable (view (beginRow l r n)) t=some z) (g : step rowTable z=none)
      (h : run rowTable (view (beginRow l r n)) u=some w) : u≤t := by
    by_contra! gt
    have gone : run rowTable (view (beginRow l r n)) (t+1)=none := by
      change (run rowTable _ t).bind _=none
      rw [f,Option.bind_some,g]
    rw [show u=t+1+(u-(t+1)) by omega,run_add,gone] at h
    contradiction
  have eq := Nat.le_antisymm (early h j f) (early f g h)
  subst b
  exact ⟨rfl,Option.some.inj (f.symm.trans h)⟩

theorem exclusive (success : HaltsIn l r n 16) (failure : HaltsIn l r n 4) : False := by
  obtain ⟨_,_,f,g,e⟩ := success
  obtain ⟨_,_,h,j,d⟩ := failure
  have e' := (unique l r f g h j).2
  rw [e',d] at e
  exact (by decide : (4:Fin 17)≠16) e

theorem reportHalt (h : SolvedRow none l r n) : HaltsIn l r n 16 := by
  obtain ⟨a,b,_,_,_,t,_,g⟩ := h
  exact ⟨t,_,iterate_sound g,rfl,rfl⟩

theorem rejectHalt (h : Failed none (beginRow l r n)) : HaltsIn l r n 4 := by
  obtain ⟨z,⟨t,g⟩,hs,hb⟩ := h
  refine ⟨t,_,iterate_sound g,?_,hs⟩
  obtain ⟨s,left,here,right⟩ := z
  dsimp only at hs hb
  subst s;subst here;rfl

theorem protectedHit (q0 : Slot) (even : n%2=0) (h : Protected n) : SolvedRow q0 l r n := by
  obtain ⟨a,b,pa,pb,rfl,safe⟩ := h
  have qa := pa.two_le
  have qb := pb.two_le
  have ta := pa.eq_two_or_odd
  have tb := pb.eq_two_or_odd
  by_cases small : a=2
  · rw [show a+b=4 by omega]
    exact four q0 l r
  exact covered q0 l r pa pb (by omega) even safe

theorem decideRow (large : 4≤n) (even : n%2=0) :
    (HaltsIn l r n 16 ↔ Protected n) ∧ (HaltsIn l r n 4 ↔ ¬Protected n) := by
  have win := fun h : Protected n => reportHalt l r (protectedHit l r none even h)
  have lose := fun h : ¬Protected n => rejectHalt l r (failRow none l r large h)
  exact ⟨⟨fun h => Classical.byContradiction (fun e => exclusive l r h (lose e)),win⟩,
    ⟨fun h e => exclusive l r (win e) h,lose⟩⟩

theorem twoResidues (large : 4≤n) (even : n%2=0) (good : n%6≠4) :
    (HaltsIn l r n 16 ↔ SplitExists n) ∧ (HaltsIn l r n 4 ↔ ¬SplitExists n) := by
  have x := decideRow l r large even
  have eq : Protected n ↔ SplitExists n := by
    refine ⟨fun h => genuine none l r (protectedHit l r none even h),fun h => ?_⟩
    exact x.1.mp (reportHalt l r ((twoClasses none l r even good).mpr h))
  rw [←eq]
  exact x

theorem complete (large : 4≤n) (even : n%2=0) :
    ∃ t z, run rowTable (view (beginRow l r n)) t=some z ∧
      step rowTable z=none ∧
      (z.1=16 ↔ Protected n) ∧ (z.1=4 ↔ ¬Protected n) := by
  have x := decideRow l r large even
  by_cases h : Protected n
  · obtain ⟨t,z,f,g,s⟩ := x.1.mpr h
    exact ⟨t,z,f,g,by rw [s];simp [h],by rw [s];simp [h]⟩
  obtain ⟨t,z,f,g,s⟩ := x.2.mpr h
  exact ⟨t,z,f,g,by rw [s];simp [h],by rw [s];simp [h]⟩

end TM17.Recover
#print axioms TM17.Recover.unique
#print axioms TM17.Recover.decideRow
#print axioms TM17.Recover.twoResidues
#print axioms TM17.Recover.complete

