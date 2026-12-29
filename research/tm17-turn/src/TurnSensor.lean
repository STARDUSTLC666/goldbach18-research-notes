import TurnBranch
/-! In this branch the same scan of the last marker inspects the
cell following the former delimiter. A right-hand composite now
reaches the spare instruction on a fully restored unary record. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
namespace TM17.Turn.Branch.Sensor
open Split (mark testTime trialCost)
variable (e : Hole) {p q : ℕ}

def endBlock (r : Bits) := one 3 (false::r)

def restart (p q : ℕ) (l r : Bits) :=
  QueueColor.trial code labels (q-2) p (false::l) (endBlock r)

/-- P0 crosses the inner delimiter by Q1 K0 N1. The rest of the
right run is consumed by B, establishing a bounded trial directly. -/
theorem join (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (sensor e) (2*q+6) (accepted p q l r) (restart p q l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  let x := false::back p l
  let y := false::endBlock r
  let z := false::one (p+2) (false::false::l)
  have g : Go (sensor e) 5 (accepted p (k+2) l r) (L 15 (one (k+1) x) y) := rfl
  have scan := Go.sweepL (show act (sensor e) 15 true=some (true,false,15) from rfl)
    (k+1) x y
  have post : Go (sensor e) 4 (L 15 x (one (k+1) y)) (R 1 z (one k y)) := rfl
  have clear := Go.sweepR (show act (sensor e) 1 true=some (false,true,1) from rfl)
    k z y
  have move := ((g.plus scan).plus post).plus clear
  unfold restart QueueColor.trial
  rw [show k+2-2=k by omega]
  change Go (sensor e) _ _ (R 1 (zero (k+1) (one (p+2) (false::false::l))) y)
  have push : zero k z=zero (k+1) (one (p+2) (false::false::l)) := by
    exact rep_push false k _
  rw [←push]
  exact move.time (by omega)

def cost (p q a : ℕ) :=
  both p q+(2*q+6)+trialCost (q-2) p+(turnCost (p+q) a+6)

theorem lift (hp : p.Prime) (hq : q.Prime) (big : 3≤q) (even : 2∣p+q) (l r : Bits) :
    ∃ a, 0<a ∧ a≤q-2 ∧ a+1∣p+q ∧
      Go (sensor e) (cost p q a) (point p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  have g := (twoPrimes true e hp hq l r).plus (join e p hq.two_le l r)
  obtain ⟨a,⟨dvd,le,mx⟩,h⟩ :=
    QueueColor.bounded (rules true e) (q-2) p (p+q) (by omega) (false::l) (endBlock r)
  have pos : 0<a := by
    by_contra! z
    exact mx 2 (by omega) (by omega) even
  refine ⟨a,pos,le,dvd,?_⟩
  exact (g.plus h).plus (turn true e (p+q) a (by omega) pos (by omega) l (one 2 (false::r)))

def signal (p q : ℕ) (l r : Bits) :=
  R (k:=17) 4 (one (q+2) (false::back p l)) (false::r)

def signalCost (p q : ℕ) := probe p q+testTime q+mark q+1

theorem report (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (sensor e) (signalCost p q) (point p q l (false::r)) (signal p q l r) := by
  obtain ⟨m,h⟩ := test true e hq (back p l) (false::r)
  have g := (leftPrime true e hp hq l (false::r)).plus h
  have le := m.proper
  have nz : mark q≠0 := fun v => bad (m.zero.mp v)
  have w := toEnd true e q (mark q) (by omega) (by omega) (back p l) (false::r)
  have finish : Go (sensor e) 1 (R 2 (one (q+1) (false::back p l)) (false::false::r))
      (signal p q l r) := rfl
  exact (g.plus w).plus finish

theorem rightStop (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    run (sensor none) (view (point p q l (false::r))) (signalCost p q)=some (view (signal p q l r)) ∧
    step (sensor none) (view (signal p q l r))=none :=
  ⟨iterate_sound (report none hp hq bad l r),rfl⟩

def start : Hole := some (true,true,16)
def padded (l r : Bits) : Tape 17 := ⟨4,zero 2 l,false,zero 11 r⟩

theorem load (l r : Bits) : Go (sensor start) 98 (padded l r) (point 5 3 l r) := by
  have s0 : Go (sensor start) 10 (padded l r)
      (R 5 (true::true::false::false::l) (true::true::false::false::false::false::false::false::false::false::r)) := rfl
  have s1 : Go (sensor start) 10 (R 5 (true::true::false::false::l) (true::true::false::false::false::false::false::false::false::false::r))
      (R 0 (false::false::l) (false::true::false::true::false::false::false::false::false::false::false::false::r)) := rfl
  have s2 : Go (sensor start) 10 (R 0 (false::false::l) (false::true::false::true::false::false::false::false::false::false::false::false::r))
      (R 11 (false::true::false::false::l) (true::true::false::false::false::false::false::false::false::false::r)) := rfl
  have s3 : Go (sensor start) 10 (R 11 (false::true::false::false::l) (true::true::false::false::false::false::false::false::false::false::r))
      (R 0 (false::false::l) (false::false::true::true::false::false::false::false::false::false::false::false::r)) := rfl
  have s4 : Go (sensor start) 10 (R 0 (false::false::l) (false::false::true::true::false::false::false::false::false::false::false::false::r))
      (R 15 (false::false::l) (true::true::false::true::true::true::false::false::false::false::false::false::r)) := rfl
  have s5 : Go (sensor start) 10 (R 15 (false::false::l) (true::true::false::true::true::true::false::false::false::false::false::false::r))
      (R 12 (true::true::false::false::l) (false::true::true::true::false::false::false::false::false::false::r)) := rfl
  have s6 : Go (sensor start) 10 (R 12 (true::true::false::false::l) (false::true::true::true::false::false::false::false::false::false::r))
      (R 2 (true::true::true::true::true::true::false::false::l) (false::false::false::false::false::false::r)) := rfl
  have s7 : Go (sensor start) 10 (R 2 (true::true::true::true::true::true::false::false::l) (false::false::false::false::false::false::r))
      (R 15 (true::true::true::true::false::false::l) (true::true::false::true::true::true::true::false::r)) := rfl
  have s8 : Go (sensor start) 10 (R 15 (true::true::true::true::false::false::l) (true::true::false::true::true::true::true::false::r))
      (R 8 (false::false::l) (true::true::true::true::true::true::false::true::true::true::true::false::r)) := rfl
  have s9 : Go (sensor start) 8 (R 8 (false::false::l) (true::true::true::true::true::true::false::true::true::true::true::false::r))
      (point 5 3 l r) := rfl
  exact (((((((((s0.plus s1).plus s2).plus s3).plus s4).plus s5).plus s6).plus s7).plus s8).plus s9)

theorem boot : run (sensor start) (blank 4) 98=some (view (point 5 3 [] [])) := by
  have init : view (padded [] [])=blank 4 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc j => exact allZero_zero 2 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 11 allZero_nil j
  rw [←init]
  exact iterate_sound (load [] [])

end TM17.Turn.Branch.Sensor
#print axioms TM17.Turn.Branch.Sensor.lift
#print axioms TM17.Turn.Branch.Sensor.report
#print axioms TM17.Turn.Branch.Sensor.rightStop
#print axioms TM17.Turn.Branch.Sensor.boot
