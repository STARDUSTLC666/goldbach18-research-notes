import ForkLift
/-! A loss of information before the old C0 dispatch, and one
rightward probe that retains the bit needed to disambiguate it. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Fork
open Split (trial mark testTime)
variable (o : Ports) (l r : Bits) {q n a : ℕ}

def right (q : ℕ) (x y : Bits) := trial (q-2) 0 x y
def cut (q : ℕ) (x y : Bits) : Tape 17 := L 2 (false::x) (one (q+1) (false::y))
def endCut (q : ℕ) (x y : Bits) : Tape 17 := R 2 (one (q+1) (false::x)) (false::y)

theorem synthetic (prime : q.Prime) (odd : q%2=1) :
    Run1 (table o) (right q l (zero 6 r)) (gate (q+6) 1 l r) := by
  have f := primeTest o prime l (zero 6 r)
  have g := oddLift o l (zero 3 r) odd
  have h := evenLift o l r (by omega : (q+3)%2=0)
  exact (Run.ofGo f).trans_run1 (g.trans_run h.run)

theorem rejected (dir : o.peek=false) (lo : 2≤n) (bad : ¬n.Prime) :
    Run1 (table o) (right n l r) (cut n l r) := by
  obtain ⟨m,h⟩ := check o lo l r
  have pos := Nat.one_le_iff_ne_zero.mpr (fun e => bad (m.zero.mp e))
  have lt := m.proper
  exact Run1.ofGo (by omega) (h.plus (back o dir pos lt.le l r))

theorem sameCut (dir : o.peek=false) (prime : q.Prime) (odd : q%2=1)
    (bad : ¬(q+6).Prime) :
    Run1 (table o) (right q l (zero 6 r)) (cut (q+6) l r) ∧
    Run1 (table o) (right (q+6) l r) (cut (q+6) l r) := by
  exact ⟨(synthetic o l r prime odd).trans_run
    (Run.ofGo (back o dir (by decide : 1≤1) (by omega : 1+1≤q+6) _ _)),
    rejected o l r dir (by omega) bad⟩

/-- Independent of the eight open actions. Includes the full tape and
the complete subsequent trajectory, after possibly different delays. -/
theorem collision (dir : o.peek=false) :
    ∃ t u : ℕ, 0<t ∧ 0<u ∧ ∀ i,
      run (table o) (view (right 3 l (zero 6 r))) (t+i) =
      run (table o) (view (right 9 l r)) (u+i) := by
  obtain ⟨x,y⟩ := sameCut o l r dir (q:=3) (by decide) (by decide) (by decide)
  obtain ⟨t,pt,f⟩ := x.reaches
  obtain ⟨u,pu,g⟩ := y.reaches
  refine ⟨t,u,pt,pu,fun i => ?_⟩
  rw [run_add,run_add,f,g]

theorem backPeek (dir : o.peek=true) (lo : 2≤a) (hi : a+1≤n) :
    Go (table o) (n+2-a+2) (gate n a l r) (cut n l r) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+2 := ⟨a-2,by omega⟩
  have h : Go (table o) 3 (gate n (b+2) l r)
      (L 2 (one (n+1-(b+2)) (false::l)) (one (b+2) (false::r))) := by
    cases o; cases ‹Bool› <;> first | rfl | contradiction
  have g := Go.sweepL (show act (table o) 2 true=some (true,false,2) from rfl)
    (n+1-(b+2)) (false::l) (one (b+2) (false::r))
  unfold one at g
  rw [rep_add,show n+1-(b+2)+(b+2)=n+1 by omega] at g
  exact (h.plus g).time (by omega)

theorem tip (dir : o.peek=true) (n : ℕ) :
    Go (table o) 1 (gate n 1 l r) (endCut n l r) := by
  unfold gate
  rw [Nat.add_sub_cancel]
  cases o; cases ‹Bool› <;> first | rfl | contradiction

theorem markerLarge (odd : q%2=1) (bad : ¬q.Prime) (m : Split.Marker q a) : 2≤a := by
  have pos := Nat.one_le_iff_ne_zero.mpr (fun e => bad (m.zero.mp e))
  by_contra! small
  have t := m.divisor
  rw [show a+1=2 by omega,Nat.dvd_iff_mod_eq_zero] at t
  omega

theorem separate (dir : o.peek=true) (lo : 3≤q) (odd : q%2=1) :
    (q.Prime → Run1 (table o) (right q l (zero 6 r)) (endCut (q+6) l r)) ∧
    (¬q.Prime → Run1 (table o) (right q l (zero 6 r)) (cut q l (zero 6 r))) := by
  refine ⟨fun p => (synthetic o l r p odd).trans_run (Run.ofGo (tip o l r dir _)),?_⟩
  intro bad
  obtain ⟨m,h⟩ := check o (by omega : 2≤q) l (zero 6 r)
  exact Run1.ofGo (by omega) (h.plus (backPeek o l _ dir (markerLarge odd bad m) m.proper.le))

/-- With C0=0RJ, the very next read in J is 0 on success and 1 on
rejection. All remaining seven actions are arbitrary. -/
theorem dispatch (dir : o.peek=true) (read : o.c0=some (false,true,9))
    (lo : 3≤q) (odd : q%2=1) :
    (q.Prime → ∃ x, Run1 (table o) (right q l (zero 7 r)) x ∧ x.s=9 ∧ x.here=false) ∧
    (¬q.Prime → ∃ x, Run1 (table o) (right q l (zero 7 r)) x ∧ x.s=9 ∧ x.here=true) := by
  have a := separate o l (false::r) dir lo odd
  constructor
  · intro prime
    have last : Go (table o) 1 (endCut (q+6) l (false::r))
        (R 9 (false::one (q+6+1) (false::l)) (false::r)) :=
      Go.stepR (show act (table o) 2 false=some (false,true,9) from read) _ _
    exact ⟨_,(a.1 prime).trans_run (Run.ofGo last),rfl,rfl⟩
  intro bad
  have last : Go (table o) 1 (cut q l (zero 7 r))
      (R 9 (false::l) (one (q+1) (false::zero 7 r))) :=
    Go.stepR (show act (table o) 2 false=some (false,true,9) from read) _ _
  exact ⟨_,(a.2 bad).trans_run (Run.ofGo last),rfl,rfl⟩
end TM17.Fork
#print axioms TM17.Fork.sameCut
#print axioms TM17.Fork.collision
#print axioms TM17.Fork.separate
#print axioms TM17.Fork.dispatch

