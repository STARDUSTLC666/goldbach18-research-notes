import KitBuild56
/-! The extra test 2, implicit in any positive sample, makes the
period criterion complete for actual seven-control machines. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Port56.Kit
open Finset
variable {S : Finset ℕ} {s : Fin 7} {q : ℕ}

def labels (S : Finset ℕ) (s : Fin 7) (b : Fin 7) :=
  decide (∃ i ∈ insert 2 S, i.Prime ∧ cell s (i-2)=b)

theorem label_two (S : Finset ℕ) (s : Fin 7) : labels S s 0=true :=
  decide_eq_true ⟨2,mem_insert_self _ _,Nat.prime_two,rfl⟩

theorem language (S : Finset ℕ) (s : Fin 7) (q : ℕ) :
    (realize s (labels S s)).language q ↔
    ∃ i ∈ insert 2 S, i.Prime ∧ cell s (i-2)=cell s (q-2) := by
  unfold Reader.language
  rw [slot_eq]
  change labels S s (cell s (q-2))=true ↔ _
  simp only [labels,decide_eq_true_eq]

abbrev misses (S : Finset ℕ) (a : ℕ) :=
  ¬∃ i ∈ insert 2 S, ∃ j ∈ insert 2 S, conflict a i j

theorem passes (h : misses S (7-s.val)) (mem : q∈S) (lo : 2≤q) :
    RightAtTwo (rows s (labels S s)) q := by
  let d := realize s (labels S s)
  apply (d.test.exact lo).mpr
  constructor
  · intro x
    obtain ⟨i,m,pr,eq⟩ := (language S s q).mp x.2
    by_contra no
    apply h
    have sq : q ∈ insert 2 S := mem_insert_of_mem mem
    rcases lt_trichotomy i q with lt|e|lt
    · obtain ⟨l,t⟩ := same_slot pr.two_le lt eq
      exact ⟨i,m,q,sq,l,lt,t,fun e => no (e.mp pr)⟩
    · exact (no (e ▸ pr)).elim
    obtain ⟨l,t⟩ := same_slot lo lt eq.symm
    exact ⟨q,sq,i,m,l,lt,t,fun e => no (e.mpr pr)⟩
  intro pr
  exact ⟨(language S s 2).mpr ⟨2,mem_insert_self _ _,Nat.prime_two,rfl⟩,
    (language S s q).mpr ⟨q,mem_insert_of_mem mem,pr,rfl⟩⟩

def feasible (S : Finset ℕ) :=
  ∃ f : Plug, Nonempty (Reader f 7) ∧
    run (board f) (blank 5) 32=some (pair 14 2 2) ∧ ∀ q∈S, RightAtTwo f q

theorem build (lo : ∀ q∈S, 2≤q) (h : ¬separates (insert 2 S)) : feasible S := by
  unfold separates at h
  obtain ⟨a,h⟩ := not_forall.mp h
  obtain ⟨ha,avoid⟩ := not_imp.mp h
  obtain ⟨l,u⟩ := mem_Icc.mp ha
  let s : Fin 7 := ⟨7-a,by omega⟩
  have back : 7-s.val=a := by unfold s;dsimp;omega
  refine ⟨rows s (labels S s),⟨realize s _⟩,origin _ _ (label_two S s),?_⟩
  intro q mem
  exact passes (s:=s) (by rw [back];exact avoid) mem (lo q mem)

theorem feasible.not_catches (h : feasible S) : ¬catches S := by
  obtain ⟨f,⟨d⟩,_,all⟩ := h
  intro u
  obtain ⟨q,e,bad⟩ := u d le_rfl
  exact bad (all q e)

theorem criterion (lo : ∀ q∈S, 2≤q) : catches S ↔ separates (insert 2 S) :=
  ⟨fun h => by by_contra e;exact (build lo e).not_catches h,assisted⟩

theorem complement (lo : ∀ q∈S, 2≤q) : feasible S ↔ ¬catches S :=
  ⟨feasible.not_catches,fun h => build lo (mt assisted h)⟩

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.passes
#print axioms Goldbach18.Port56.Kit.build
#print axioms Goldbach18.Port56.Kit.criterion
#print axioms Goldbach18.Port56.Kit.complement
