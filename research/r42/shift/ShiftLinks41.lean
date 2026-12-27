import ShiftFamilyBlank41

/-! The four pairs of local moves that perform the required
short turn, expressed without specializing the other state labels. -/
set_option autoImplicit false
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} (s : Shift M)

def familyLinks : Prop :=
  (act M s.u false = some (false,false,s.v) ∧
    (act M s.w false = some (false,false,s.v) ∨ act M s.w false = some (true,false,s.w))) ∨
  (act M s.u false = some (false,false,s.w) ∧
    (act M s.w false = some (true,false,s.v) ∨ act M s.w false = some (true,false,s.w)))

theorem family_turn (h : s.familyLinks) :
    s.leftVW s.u ∧ s.leftVW s.w ∧ ∃ t ≤ 6, s.turns t := by
  have pre (x : Fin k) (u : act M s.u false = some (false,false,x)) (l r : Bits) :
      Go M 2 (R s.qO (false::true::l) (false::false::r))
        (L x (false::false::true::l) (false::r)) :=
    (Go.stepR s.o0 (false::true::l) (false::r)).plus
      (Go.stepL u (false::false::true::l) r)
  rcases h with ⟨u,w⟩|⟨u,w⟩
  · refine ⟨⟨_,_,u,by simp⟩,?_,?_⟩
    · rcases w with h|h <;> exact ⟨_,_,h,by simp⟩
    rcases w with h|h
    · refine ⟨6,le_rfl,?_⟩
      intro l r
      have a := Go.stepL s.v0 (false::true::l) (false::r)
      have b := Go.stepL h (true::l) (true::false::r)
      have c := Go.stepR s.v1 l (false::true::false::r)
      have d := Go.stepL s.v0 (true::l) (true::false::r)
      exact ((((pre _ u l r).plus a).plus b).plus c).plus d
    · refine ⟨4,by decide,?_⟩
      intro l r
      have a := Go.stepL s.v0 (false::true::l) (false::r)
      have b := Go.stepL h (true::l) (true::false::r)
      exact ((pre _ u l r).plus a).plus b
  · refine ⟨⟨_,_,u,by simp⟩,?_,4,by decide,?_⟩
    · rcases w with h|h <;> exact ⟨_,_,h,by simp⟩
    intro l r
    rcases w with h|h
    · have a := Go.stepL h (false::true::l) (false::r)
      have b := Go.stepL s.v0 (true::l) (true::false::r)
      exact ((pre _ u l r).plus a).plus b
    · have a := Go.stepL h (false::true::l) (false::r)
      have b := Go.stepL h (true::l) (true::false::r)
      exact ((pre _ u l r).plus a).plus b

theorem no_blank_links (hc : act M s.qC false = none) (h : s.familyLinks)
    {q : Fin k} (mem : q ∈ s.qC :: s.roles18) :
    ¬ reaches M (blank q) (pair s.qO 2 2) := by
  obtain ⟨hu,hw,t,b,turn⟩ := s.family_turn h
  exact s.no_blank_turn turn b hc hu hw mem

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.family_turn
#print axioms Goldbach18.Mirror41.Shift.no_blank_links
