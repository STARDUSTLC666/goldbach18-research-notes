import Ports41
/-! Four states serve both returns. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Mirror41
variable {k : ℕ} {M : Machine k}
structure Shift (M : Machine k) extends Ports M where
  u : Fin k
  v : Fin k
  w : Fin k
  y : Fin k
  o0 : act M qO false = some (false,true,u)
  u1 : act M u true = some (false,true,v)
  v0 : act M v false = some (true,false,w)
  v1 : act M v true = some (true,true,v)
  w1 : act M w true = some (false,false,y)
  y0 : act M y false = some (true,false,qX)
  y1 : act M y true = some (true,false,y)

namespace Shift
variable (s : Shift M)
def turns (t : ℕ) : Prop :=
  ∀ l r : Bits, Go M t
    (R s.qO (false::true::l) (false::false::r))
    (L s.w (true::l) (true::true::false::r))

theorem ordinary (a q : ℕ) (l r : Bits) :
    Go M (2*(a+1)+5) (s.left (a+1) q l r)
      (pairTape s.qO a (q+1) (false::l) r) := by
  let T := one (q+1) (false::r)
  have f := Go.stepR s.o0 (false::l) (one (a+1+1) (false::T))
  have g := Go.stepR s.u1 (false::false::l) (one (a+1) (false::T))
  have h := Go.sweepR s.v1 (a+1) (false::false::false::l) (false::T)
  have x := Go.stepL s.v0 (one (a+1) (false::false::false::l)) T
  have d := Go.stepL s.w1 (one a (false::false::false::l)) (true::T)
  have e := Go.sweepL s.y1 a (false::false::false::l) (false::true::T)
  have j := Go.stepL s.y0 (false::false::l) (one a (false::true::T))
  have m := Go.stepR s.cX0 (false::l) (true::one a (false::true::T))
  exact (((((((f.plus g).plus h).plus x).plus d).plus e).plus j).plus m).time (by omega)

theorem temporary {t : ℕ} (turn : s.turns t) (p q : ℕ) (l r : Bits) :
    Go M (t+p+q+5) (s.right p q l (false::false::r))
      (s.left (p+q+1) 1 l r) := by
  let T := one (p+1) (false::false::l)
  let V := true::true::false::r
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

theorem combined {t : ℕ} (turn : s.turns t) (p q : ℕ) (l r : Bits) :
    Go M (t+3*p+3*q+12) (s.right p q l (false::false::r))
      (pairTape s.qO (p+q) 2 (false::l) r) := by
  exact ((s.temporary turn p q l r).plus (s.ordinary (p+q) 1 l r)).time (by omega)

theorem updates {t : ℕ} (turn : s.turns t) : pairRules M s.qO := by
  intro p q hp hq
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  constructor
  · intro both
    have r := ((s.hit a b [] [false,false] both).trans_run
      (Run.ofGo (s.combined turn (a+2) (b+2) [] []))).reaches
    rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
      view_pairTape (allZero_cons allZero_nil) allZero_nil] at r
    exact r
  intro other
  have r := ((s.miss a b [] [] other).trans_run
    (Run.ofGo (s.ordinary (a+1) (b+2) [] []))).reaches
  rw [view_pairTape (allZero_cons allZero_nil) allZero_nil,
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at r
  exact r

end Shift
end Goldbach18.Mirror41
#print axioms Goldbach18.Mirror41.Shift.ordinary
#print axioms Goldbach18.Mirror41.Shift.temporary
#print axioms Goldbach18.Mirror41.Shift.combined
#print axioms Goldbach18.Mirror41.Shift.updates
