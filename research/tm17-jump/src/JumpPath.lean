import JumpCore
/-! Return both kinds of failed trials before the outermost success
instruction O0. A cross of width two may bypass the even predecessor. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
namespace TM17.Jump
open Turn (point gate trial back accepted both probe)
open Split (mark testTime)
variable (j : Variant) (f : Free) {p q : ℕ}

def pair (p q : ℕ) (l r : Bits) :=
  march p l (one (q+1) (false::false::r))

theorem start (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (table j f) (home j p) (pair p q l r) (point p q l (false::r)) :=
  launch j f hp l _

theorem leftReturn (p q a : ℕ) (ha : 0<a) (le : a≤p) (l r : Bits) :
    Go (table j f) (a+4) (gate p a (false::l) (one (q+1) (false::false::r)))
      (pair (p-1) (q+1) l r) := by
  have h := toEnd j f p a ha le (false::l) (one (q+1) (false::false::r))
  have post : Go (table j f) 4
      (R 2 (one (p+1) (false::false::l)) (false::one (q+1) (false::false::r)))
      (L 15 (one p (false::false::l)) (false::one (q+2) (false::false::r))) := rfl
  unfold pair march Turn.back
  rw [show p-1+1=p by omega]
  exact h.plus post

def across (j : Variant) (p q a : ℕ) := a+3+(q+1)+crossCost p j

/-- The right-hand trailing zero is restored. Only its following
blank is inspected. From P at the split, a local crossing (or a
second sweep for variant 9) now repeats the first return. -/
theorem rightReturn (hp : 2≤p) (q a : ℕ) (ha : 0<a) (le : a≤q) (l r : Bits) :
    Go (table j f) (across j p q a) (gate q a (back p l) (false::r))
      (pair (p-width j) (q+width j) l r) := by
  let x := false::back p l
  let y := false::false::r
  have h := toEnd j f q a ha le (back p l) (false::r)
  have post : Go (table j f) 3 (R 2 (one (q+1) x) y) (L 15 (one (q+1) x) y) := rfl
  have rev := Go.sweepL (show act (table j f) 15 true=some (true,false,15) from rfl)
    (q+1) x y
  have shift := cross j f hp l (one q y)
  change Go (table j f) _ _
    (march (p-width j) l (one (width j) (one (q+1) y))) at shift
  unfold one at shift
  rw [rep_add,show width j+(q+1)=q+width j+1 by omega] at shift
  exact ((h.plus post).plus rev).plus shift

theorem compositeLeft (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table j f) (testTime p+(mark p+4))
      (point p q l (false::r)) (pair (p-1) (q+1) l r) := by
  obtain ⟨m,h⟩ := test j f (n:=p) (by omega) (false::l) (one (q+1) (false::false::r))
  have ne : mark p≠0 := fun z => bad (m.zero.mp z)
  have small := m.proper
  exact h.plus (leftReturn j f p q _ (by omega) (by omega) l r)

theorem compositeRight (hp : 2≤p) (pr : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (table j f) (both p q + across j p q (mark q))
      (point p q l (false::r)) (pair (p-width j) (q+width j) l r) := by
  obtain ⟨m,h⟩ := test j f hq (back p l) (false::r)
  have ne : mark q≠0 := fun z => bad (m.zero.mp z)
  have small := m.proper
  exact ((leftPrime j f pr hq l (false::r)).plus h).plus
    (rightReturn j f hp q _ (by omega) (by omega) l r)

theorem nextRight (hp : 2≤p) (pr : p.Prime) (hq : 2≤q) (bad : ¬q.Prime)
    (enough : 2≤p-width j) (l r : Bits) :
    Go (table j f) (both p q+across j p q (mark q)+home j (p-width j))
      (point p q l (false::r)) (point (p-width j) (q+width j) l (false::r)) :=
  (compositeRight j f hp pr hq bad l r).plus (start j f enough _ l r)

def success (p q : ℕ) (l r : Bits) :=
  R (k:=17) 14 (false::one (q+1) (false::back p l)) (false::r)

theorem done (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table j f) (both p q+1) (point p q l (false::r)) (success p q l r) := by
  obtain ⟨u,t⟩ := test j f hq.two_le (back p l) (false::r)
  rw [u.zero.mpr hq] at t
  exact ((leftPrime j f hp hq.two_le l _).plus t).plus
    (show Go (table j f) 1 (gate q 0 (back p l) (false::r)) (success p q l r) from rfl)

theorem stop (h : j.val<10) (p q : ℕ) (l r : Bits) :
    step (table j none) (view (success p q l r))=none := by
  change (outer j none).map _=none
  rw [outer,ite_eq_left h];rfl

end TM17.Jump
#print axioms TM17.Jump.leftReturn
#print axioms TM17.Jump.rightReturn
#print axioms TM17.Jump.compositeRight
#print axioms TM17.Jump.nextRight
#print axioms TM17.Jump.done
#print axioms TM17.Jump.stop
