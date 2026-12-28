import RecoverDecision
import RecoverRows
/-! Exact meaning of the two outlets. The all-zero initialisation with
the free slot left undefined only lasts four steps. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Recover
variable (l r : Bits) {n : ℕ}

def LowerTwin (p : ℕ) : Prop := 11≤p ∧ (p+2).Prime

theorem failureMeaning (large : 4≤n) (even : n%2=0) :
    HaltsIn l r n 4 ↔
      ∀ a b : ℕ, a.Prime → b.Prime → a+b=n → LowerTwin a ∧ LowerTwin b := by
  rw [(decideRow l r large even).2]
  constructor
  · intro bad a b pa pb eq
    by_contra! h
    apply bad
    by_cases low : b<11
    · exact ⟨_,_,pa,pb,eq,.inl low⟩
    by_cases small : a<11
    · exact ⟨_,_,pb,pa,by omega,.inl small⟩
    by_cases ta : (a+2).Prime
    · exact ⟨_,_,pb,pa,by omega,.inr (fun tb =>
        (h ⟨by omega,ta⟩) ⟨by omega,tb⟩)⟩
    exact ⟨_,_,pa,pb,eq,.inr ta⟩
  · rintro all ⟨a,b,pa,pb,eq,h⟩
    obtain ⟨⟨_,ta⟩,⟨lo,_⟩⟩ := all a b pa pb eq
    exact h.elim (by omega) (fun bad => bad ta)

theorem exit98 :
    run rowTable (view (beginRow l r 98)) 3404972=some (view (report 79 19 l r)) ∧
    step rowTable (view (report 79 19 l r))=none :=
  ⟨iterate_sound (row98 none l r),rfl⟩

theorem exit148 :
    run rowTable (view (beginRow l r 148)) 12198544=some (view (report 131 17 l r)) ∧
    step rowTable (view (report 131 17 l r))=none :=
  ⟨iterate_sound (row148 none l r),rfl⟩

theorem blankEnds :
    ∃ z, run rowTable (blank 0) 4=some z ∧ z.1=16 ∧ step rowTable z=none := by
  let t : Tape 17 := ⟨16,[true,false,true,true],false,[]⟩
  have h : Go rowTable 4 (vacant 0) t := by rfl
  have g := iterate_sound h
  rw [view_vacant] at g
  exact ⟨_,g,rfl,rfl⟩

end TM17.Recover
#print axioms TM17.Recover.failureMeaning
#print axioms TM17.Recover.exit98
#print axioms TM17.Recover.exit148
#print axioms TM17.Recover.blankEnds

