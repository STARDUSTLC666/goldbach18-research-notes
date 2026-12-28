import Decode56
/-! Exactly 17,280 labeled tables in this wiring family give the eight
specified answers. Count tables themselves, not just truth tables. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Wire56
open Port56 Port56Tail
variable {x : Raw}

theorem encode (h : Nine (plug x)) : ∃ y, wire y=x := by
  obtain ⟨p,a⟩ := permute h
  obtain ⟨z,b⟩ := destination h
  obtain ⟨t,c⟩ := exits h
  let y : Layout := (p,z,t)
  refine ⟨y,?_⟩
  apply Prod.ext <;> funext j <;> obtain ⟨i,rfl⟩ := (rename y.1).surjective j
  · rw [follow]
    change rename p (Kit.next (dest z) i)=x.1 (rename p i)
    rw [a,a,←step_eq]
    by_cases j : i.val+1<7
    · rw [Kit.next,dite_eq_left j]
    have : i.val+1=7 := by omega
    rw [Kit.next,dite_eq_right j,this,b]
  rw [label]
  change paint t i=x.2 (rename p i)
  rw [a,c]

def Family := {M : Machine 18 // ∃ f : Plug, Routed f ∧ M=board f}
def Selected := {M : Machine 18 // ∃ f : Plug, Routed f ∧ Nine f ∧ M=board f}

def allTables (x : Raw) : Family := ⟨table x,plug x,routed x,rfl⟩
def roster (y : Layout) : Selected := ⟨table (wire y),_,routed _,valid y,rfl⟩

theorem all_bij : Function.Bijective allTables := by
  refine ⟨fun _ _ e => inject (congrArg Subtype.val e),?_⟩
  rintro ⟨M,f,r,h⟩
  obtain ⟨x,e⟩ := fill r
  exact ⟨x,Subtype.ext (e.trans h.symm)⟩

theorem bij : Function.Bijective roster := by
  refine ⟨fun _ _ e => unique (inject (congrArg Subtype.val e)),?_⟩
  rintro ⟨M,f,r,h,w⟩
  obtain ⟨x,e⟩ := fill r
  have ok : Nine (plug x) := by
    unfold Nine RightAtTwo grows drops
    change board (plug x) = board f at e
    rw [e];exact h
  obtain ⟨y,v⟩ := encode ok
  refine ⟨y,Subtype.ext ?_⟩
  change table (wire y)=M
  rw [v,e,w]

theorem count : Nat.card Family=1801088541 ∧ Nat.card Selected=17280 := by
  rw [←Nat.card_congr (Equiv.ofBijective allTables all_bij),
      ←Nat.card_congr (Equiv.ofBijective roster bij)]
  refine ⟨number,?_⟩
  simp [Layout,Perm6,Flags,Z,Nat.card_eq_fintype_card,Fintype.card_perm,Nat.factorial]

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.encode
#print axioms Goldbach18.Wire56.all_bij
#print axioms Goldbach18.Wire56.bij
#print axioms Goldbach18.Wire56.count
