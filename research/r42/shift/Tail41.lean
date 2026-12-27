import Spill41
/-! A turn acting on only the last cell can be composed with arbitrary right tails.
The left block in the pair may gain m extra cells, with m determined locally. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} (s : Shift M)

def loose (p : ℕ) (r : Bits) := R s.qO [false,false] (one (p+1) (false::r))
def hold (p : ℕ) (r : Bits) := R s.qO [false] (false::one (p+1) (false::r))
def endC (p : ℕ) (r : Bits) := R s.qC
  (true::false::false::one (p+1) [false,false]) (false::r)
def Kick (m : ℕ) (r : Bits) : Prop :=
  ∀ l : Bits, Run M (R s.qO (false::true::l) [false,false,false,false])
    (L s.w (one (m+1) l) r)

theorem shrink (a : ℕ) (t : Bits) :
    Run M (s.hold (a+1) t) (s.loose a (true::t)) := by
  have f := Go.stepR s.o0 [false] (one (a+1+1) (false::t))
  have g := Go.stepR s.u1 [false,false] (one (a+1) (false::t))
  have h := Go.sweepR s.v1 (a+1) [false,false,false] (false::t)
  have x := Go.stepL s.v0 (one (a+1) [false,false,false]) t
  have d := Go.stepL s.w1 (one a [false,false,false]) (true::t)
  have e := Go.sweepL s.y1 a [false,false,false] (false::true::t)
  have j := Go.stepL s.y0 [false,false] (one a (false::true::t))
  have m := Go.stepR s.cX0 [false] (true::one a (false::true::t))
  exact Run.ofGo (((((((f.plus g).plus h).plus x).plus d).plus e).plus j).plus m)

theorem foldEnd {m : ℕ} {r : Bits} (kick : s.Kick m r) (p q : ℕ) :
    Run M (s.right p q [] [false,false,false,false]) (s.loose (p+q+m) (true::r)) := by
  let T := one (p+1) [false,false]
  have f := kick (one q (false::T))
  have e : one (m+1) (one q (false::T)) = true::one (q+m) (false::T) := by
    change one (m+1) (one q (false::T)) = one (q+m+1) _
    unfold one; rw [rep_add,show m+1+q=q+m+1 by omega]
  rw [e] at f
  have g := Go.stepL s.w1 (one (q+m) (false::T)) r
  have h := Go.sweepL s.y1 (q+m) (false::T) (false::r)
  have j := Go.stepL s.y0 T (one (q+m) (false::r))
  have z := s.across p [false] (true::one (q+m) (false::r))
  have next := Go.stepR s.cX0 [] (false::one (p+q+m+2) (false::r))
  have w := ((g.plus h).plus j).plus z
  have sum : one (p+1) (true::one (q+m) (false::r)) = one (p+q+m+2) (false::r) := by
    change one (p+1) (one (q+m+1) (false::r)) = _
    unfold one; rw [rep_add,show p+1+(q+m+1)=p+q+m+2 by omega]
  rw [sum] at w
  exact (f.trans (Run.ofGo (w.plus next))).trans (s.shrink (p+q+m) r)

theorem afterKick {m : ℕ} {r : Bits} (kick : s.Kick m r) (a b : ℕ)
    (both : (a+2).Prime ∧ (b+2).Prime) :
    reaches M (pair s.qO (a+2) (b+2)) (view (s.loose (a+2+(b+2)+m) (true::r))) := by
  have h := ((s.hit a b [] [false,false,false,false] both).trans_run
    (s.foldEnd kick (a+2) (b+2))).reaches
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons
    (allZero_cons (allZero_cons (allZero_cons allZero_nil))))] at h
  exact h

theorem tailStop (a : ℕ) (r : Bits) (hp : (a+2).Prime) :
    reaches M (view (s.loose (a+2) (true::true::false::r))) (view (s.endC (a+2) r)) := by
  let L' := false::one (a+3) [false,false]
  have h := s.prime a hp [false] (true::true::false::r)
  have e := Go.stepR s.cO1 L' (true::false::r)
  have g := Go.stepR s.cM1 (false::L') (false::r)
  exact (h.trans_run (Run.ofGo (e.plus g))).reaches

theorem repair (a : ℕ) (r : Bits) (h : ¬(a+2).Prime) :
    reaches M (view (s.loose (a+2) r)) (view (s.loose (a+1) (true::r))) := by
  have miss := s.rejected a [false] r h
  have push := Go.stepR s.cX0 [] (false::one (a+3) (false::r))
  exact ((miss.trans_run (Run.ofGo push)).trans_run (s.shrink (a+1) r)).reaches

theorem terminal {p : ℕ} {r : Bits} (hc : act M s.qC false = none) :
    step M (view (s.endC p r)) = none := by
  change (act M s.qC false).map _ = _
  rw [hc]
  rfl

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.afterKick
#print axioms Goldbach18.Mirror41.Shift.tailStop
#print axioms Goldbach18.Mirror41.Shift.repair
