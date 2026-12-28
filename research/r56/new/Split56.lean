import Cases56
/-! Exact sizes of the three disjoint classes of labeled machines. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Wire56

def sectionAt (z : Z) := {M : Selected // Case z M.val}
def listAt (z : Z) (u : Perm6 × Flags) : sectionAt z :=
  ⟨roster (u.1,z,u.2),occurs (u.1,z,u.2)⟩

theorem list_bij (z : Z) : Function.Bijective (listAt z) := by
  constructor
  · intro a b e
    have v : roster (a.1,z,a.2)=roster (b.1,z,b.2) := congrArg Subtype.val e
    have h := Prod.mk.inj (bij.1 v)
    exact Prod.ext h.1 (Prod.mk.inj h.2).2
  rintro ⟨M,h⟩
  obtain ⟨⟨p,w,b⟩,rfl⟩ := bij.2 M
  have eq : z=w := exclusive _ z w h (occurs (p,w,b))
  subst w
  exact ⟨(p,b),rfl⟩

theorem count_phase (z : Z) : Nat.card (sectionAt z)=5760 := by
  rw [←Nat.card_congr (Equiv.ofBijective (listAt z) (list_bij z))]
  simp [Perm6,Flags,Z,Nat.card_eq_fintype_card,Fintype.card_perm,Nat.factorial]

theorem split_exact :
    Nat.card {m : Selected // At m.val 1160}=5760 ∧
    Nat.card {m : Selected // Away m.val}=5760 ∧
    Nat.card {m : Selected // At m.val 1520}=5760 :=
  ⟨count_phase 0,count_phase 1,count_phase 2⟩

theorem every (m : Selected) : At m.val 1160 ∨ Away m.val ∨ At m.val 1520 := by
  obtain ⟨⟨p,w,b⟩,rfl⟩ := bij.2 m
  fin_cases w
  · exact .inl (occurs (p,0,b))
  · exact .inr (.inl (occurs (p,1,b)))
  exact .inr (.inr (occurs (p,2,b)))

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.list_bij
#print axioms Goldbach18.Wire56.split_exact
#print axioms Goldbach18.Wire56.every
