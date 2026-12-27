import Collision41
/-! Why the write that seeds the initial pair may prevent a valid update. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} {start stop : Fin k} (s : Shift M)

def spill (t : ℕ) : Prop :=
  ∀ l r : Bits, Go M t
    (R s.qO (false::true::l) (false::false::false::r))
    (L s.w (true::l) (true::true::true::false::r))

theorem makesSpill (u0 : act M s.u false = some (true,false,s.v))
    (w0 : act M s.w false = some (false,false,s.v) ∨
      act M s.w false = some (true,false,s.w)) : ∃ t, s.spill t := by
  have pre (l r : Bits) : Go M 3
      (R s.qO (false::true::l) (false::false::false::r))
      (L s.w (false::true::l) (true::true::false::r)) := by
    have a := Go.stepR s.o0 (false::true::l) (false::false::r)
    have b := Go.stepL u0 (false::false::true::l) (false::r)
    have c := Go.stepL s.v0 (false::true::l) (true::false::r)
    exact (a.plus b).plus c
  rcases w0 with h | h
  · refine ⟨6,?_⟩
    intro l r
    have d := Go.stepL h (true::l) (true::true::false::r)
    have e := Go.stepR s.v1 l (false::true::true::false::r)
    have f := Go.stepL s.v0 (true::l) (true::true::false::r)
    exact (((pre l r).plus d).plus e).plus f
  · refine ⟨4,?_⟩
    intro l r
    exact (pre l r).plus (Go.stepL h (true::l) (true::true::false::r))

theorem extraTmp {t : ℕ} (turn : s.spill t) (p q : ℕ) (l r : Bits) :
    Go M (t+p+q+5) (s.right p q l (false::false::false::r))
      (s.left (p+q+1) 2 l r) := by
  let T := one (p+1) (false::false::l)
  let V := true::true::true::false::r
  have f := turn (one q (false::T)) r
  have g := Go.stepL s.w1 (one q (false::T)) V
  have h := Go.sweepL s.y1 q (false::T) (false::V)
  have j := Go.stepL s.y0 T (one q (false::V))
  have z := s.across p (false::l) (true::one q (false::V))
  have m := Go.stepR s.cX0 l (false::one (p+q+2) (false::V))
  have w := (((f.plus g).plus h).plus j).plus z
  have sum : one (p+1) (true::one q (false::V)) = one (p+q+2) (false::V) := by
    change one (p+1) (one (q+1) (false::V)) = _
    unfold one; rw [rep_add,show p+1+(q+1)=p+q+2 by omega]
  rw [sum] at w
  exact (w.plus m).time (by omega)

theorem triple {t : ℕ} (turn : s.spill t) (p q : ℕ) (l r : Bits) :
    Go M (t+3*p+3*q+12) (s.right p q l (false::false::false::r))
      (pairTape s.qO (p+q) 3 (false::l) r) := by
  exact ((s.extraTmp turn p q l r).plus (s.ordinary (p+q) 2 l r)).time (by omega)


theorem extra {t : ℕ} (turn : s.spill t)
    (a b : ℕ) (both : (a+2).Prime ∧ (b+2).Prime) :
    reaches M (pair s.qO (a+2) (b+2)) (pair s.qO (a+2+(b+2)) 3) := by
  have r := ((s.hit a b [] [false,false,false] both).trans_run
    (Run.ofGo (s.triple turn (a+2) (b+2) [] []))).reaches
  rw [view_pairTape (allZero_cons allZero_nil)
    (allZero_cons (allZero_cons (allZero_cons allZero_nil))),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at r
  exact r

theorem impossible (u0 : act M s.u false = some (true,false,s.v))
    (w0 : act M s.w false = some (false,false,s.v) ∨
      act M s.w false = some (true,false,s.w)) :
    ¬Spec M start s.qO stop := by
  intro spec
  obtain ⟨n,h⟩ := s.makesSpill u0 w0
  exact collision spec (s.extra h 3 1 (by decide)) (s.extra h 9 1 (by decide))

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.extra
#print axioms Goldbach18.Mirror41.Shift.impossible
