import Conflicts41
import Cover41
/-! A complete case split when both zero entries go left to v or w. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} {start z : Fin k} (s : Shift M)

theorem viaV {a : Bool} (u : act M s.u false = some (a,false,s.v)) (l r : Bits) :
    Go M 3 (R s.qO (false::true::l) (false::false::r))
      (L s.w (false::true::l) (true::a::r)) := by
  have h := Go.stepR s.o0 (false::true::l) (false::r)
  have b := Go.stepL u (false::false::true::l) r
  exact (h.plus b).plus (Go.stepL s.v0 (false::true::l) (a::r))

theorem viaW {a b : Bool} {x : Fin k} (u : act M s.u false = some (a,false,s.w))
    (w : act M s.w false = some (b,false,x)) (l r : Bits) :
    Go M 3 (R s.qO (false::true::l) (false::false::r))
      (L x (false::true::l) (b::a::r)) := by
  have h := Go.stepR s.o0 (false::true::l) (false::r)
  have d := Go.stepL u (false::false::true::l) r
  exact (h.plus d).plus (Go.stepL w (false::true::l) (a::r))

theorem doubleV (u : act M s.u false = some (false,false,s.v))
    (w : act M s.w false = some (true,false,s.v)) : s.Kick 2 [true,false,false] := by
  intro l
  have a := s.viaV u l [false,false]
  have b := Go.stepL w (true::l) [true,false,false,false]
  have c := Go.sweepR s.v1 3 l [false,false,false]
  have d := Go.stepL s.v0 (one 3 l) [false,false]
  exact Run.ofGo (((a.plus b).plus c).plus d)

theorem tripleV (u : act M s.u false = some (true,false,s.v))
    (w : act M s.w false = some (true,false,s.v)) : s.Kick 3 [true,false] := by
  intro l
  have a := s.viaV u l [false,false]
  have b := Go.stepL w (true::l) [true,true,false,false]
  have c := Go.sweepR s.v1 4 l [false,false]
  have d := Go.stepL s.v0 (one 4 l) [false]
  exact Run.ofGo (((a.plus b).plus c).plus d)

theorem spillW (u : act M s.u false = some (true,false,s.w))
    (w : act M s.w false = some (true,false,s.v) ∨
      act M s.w false = some (true,false,s.w)) : s.spill 4 := by
  intro l r
  rcases w with w|w
  · exact (s.viaW u w l (false::r)).plus
      (Go.stepL s.v0 (true::l) (true::true::false::r))
  · exact (s.viaW u w l (false::r)).plus
      (Go.stepL w (true::l) (true::true::false::r))

theorem linkOptions {p : Fin k} (h : s.leftVW p) :
    (act M p false = some (false,false,s.v) ∨ act M p false = some (true,false,s.w)) ∨
    act M p false = some (false,false,s.w) ∨ act M p false = some (true,false,s.v) := by
  obtain ⟨b,q,r,mem⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> cases b <;> rw [r] <;> tauto

theorem properOnly (spec : Spec M start s.qO z) (hc : act M s.qC false = none)
    (U : s.leftVW s.u) (W : s.leftVW s.w) : s.familyLinks := by
  obtain ⟨a,p,u,mem⟩ := U
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · rcases s.linkOptions W with w|w|w
    · cases a
      · exact Or.inl ⟨u,w⟩
      · exact (s.impossible u w spec).elim
    · exfalso
      apply s.noGap spec (r := [true,a,false,false]) hc
      intro l
      exact Run.ofGo ((s.viaV u l [false,false]).plus
        (Go.stepL w (true::l) [true,a,false,false]))
    · exfalso
      cases a
      · exact s.noTwo spec hc (s.doubleV u w)
      · exact s.noThree spec hc (s.tripleV u w)
  · by_cases first : act M s.w false = some (false,false,s.v)
    · exfalso
      apply s.noShort spec (r := [a,false,false]) hc
      intro l
      exact Run.ofGo ((s.viaW u first l [false,false]).plus
        (Go.stepL s.v0 (true::l) [false,a,false,false]))
    by_cases second : act M s.w false = some (false,false,s.w)
    · exfalso
      apply s.noGap spec (r := [false,a,false,false]) hc
      intro l
      exact Run.ofGo ((s.viaW u second l [false,false]).plus
        (Go.stepL second (true::l) [false,a,false,false]))
    have opt : act M s.w false = some (true,false,s.v) ∨
        act M s.w false = some (true,false,s.w) := by
      rcases s.linkOptions W with h|h
      · exact .inr (h.resolve_left first)
      · exact .inl (h.resolve_left second)
    cases a
    · exact Or.inr ⟨u,opt⟩
    · have leak := s.spillW u opt
      exact (collision spec (s.extra leak 3 1 (by decide)) (s.extra leak 9 1 (by decide))).elim

theorem twentyNeeded (spec : Spec M start s.qO z)
    (U : s.leftVW s.u) (W : s.leftVW s.w) : 20 ≤ k := by
  by_contra! few
  obtain ⟨_,hc,whereStart⟩ := s.pinned (by omega) U W spec
  exact s.no_blank_links hc (s.properOnly spec hc U W) whereStart spec.boot

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.properOnly
#print axioms Goldbach18.Mirror41.Shift.twentyNeeded
