import QueueColor
/-! Parametric single-tape pair walker. The modulus test and
the tape API come from the earlier packages listed in NOTICE. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Fork

open Split (mark Marker testTime)
def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩

structure Labels (k : ℕ) where
  u : QueueColor.Labels k
  C : Fin k
  E : Fin k
  J : Fin k
  O : Fin k
  P : Fin k

variable {k : ℕ}

structure Rules (j : Labels k) (m : Machine k) : Prop extends
    QueueColor.Rules code j.u m where
  d0 : act m j.u.D false=some (false,true,j.C)
  d1 : act m j.u.D true=some (true,true,j.E)
  c0 : act m j.C false=some (true,false,j.u.M)
  c1 : act m j.C true=some (true,true,j.u.M)
  e0 : act m j.E false=some (true,true,j.J)
  e1 : act m j.E true=some (true,true,j.E)
  j0 : act m j.J false=some (false,false,j.J)
  j1 : act m j.J true=some (false,false,j.O)
  o0 : act m j.O false=some (false,false,j.P)
  o1 : act m j.O true=some (true,false,j.O)
  p0 : act m j.P false=some (false,true,j.u.D)
  p1 : act m j.P true=some (true,true,j.E)

def pair (j : Labels k) (p q : ℕ) (l r : Bits) :=
  R j.u.B (zero (p-1) (true::true::false::false::l))
    (false::one (q+1) (false::false::r))

def gate (j : Labels k) (n a : ℕ) (l r : Bits) :=
  R j.u.D (one (n-a+1) (false::l)) (one a (false::r))

def right (j : Labels k) (p q a : ℕ) (l r : Bits) :=
  gate j q a (one (p+1) (false::false::l)) (false::r)

def join (j : Labels k) (p q : ℕ) (l r : Bits) :=
  R j.E (one (p+1) (false::false::l)) (false::one (q+1) (false::false::r))

variable {j : Labels k} {m : Machine k} (w : Rules j m)
variable {n p q a : ℕ}
include w

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go m (testTime n)
      (R j.u.B (zero (n-1) (true::true::false::l)) (false::r))
      (gate j n (mark n) l r) := by
  have h := QueueColor.test w.toRules hn l r
  unfold QueueColor.trial at h
  rw [show n-2+1=n-1 by omega] at h
  exact h

theorem leftTest (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go m (testTime p) (pair j p q l r)
      (gate j p (mark p) (false::l) (one (q+1) (false::false::r))) :=
  (test w hp _ _).2

theorem enter (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go m (q+2) (gate j p 0 (false::l) (one (q+1) (false::false::r)))
      (R j.u.B (zero (q-1) (true::true::false::one (p+1) (false::false::l)))
        (false::false::r)) := by
  let x := one (p+1) (false::false::l)
  let t := one (q-1) (false::false::r)
  have u := Go.stepR w.d0 x (true::true::t)
  have v := Go.stepR w.c1 (false::x) (true::t)
  have b := Go.stepR w.mn (true::false::x) t
  have s := Go.sweepR w.br (q-1) (true::true::false::x) (false::false::r)
  have g := ((u.plus v).plus b).plus s
  unfold gate
  rw [show q+1=q-1+2 by omega]
  exact g.time (by omega)

theorem secondTest (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go m (testTime p+(q+2)+testTime q)
      (pair j p q l r) (right j p q (mark q) l r) := by
  have g := leftTest w hp.two_le q l r
  rw [(test w hp.two_le [] []).1.zero.mpr hp] at g
  exact (g.plus (enter w p hq l r)).plus (test w hq _ _).2

theorem accepted (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go m (testTime p+(q+2)+testTime q)
      (pair j p q l r) (right j p q 0 l r) := by
  have g := secondTest w hp hq.two_le l r
  rwa [(test w hq.two_le [] []).1.zero.mpr hq] at g

end TM17.Fork
#print axioms TM17.Fork.accepted
