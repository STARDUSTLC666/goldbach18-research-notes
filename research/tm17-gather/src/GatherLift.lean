import GatherCore
/-! O0=1LL and the fixed trial core turn an odd success into
a positive marker on a larger operand. The continuation is open. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Gather
open Split (counter trial mark)
variable (o : Slot) (l r : Bits) {p q n a : ℕ}

theorem startL (q : ℕ) :
    Go (table o) 8 (gate q 0 l (zero 3 r)) (counter 1 0 1 q l r) := by rfl

theorem shifts (a b s t : ℕ) (h : t%2=0) (one : a+b=1) :
    Run (table o) (counter a b s t l r) (counter a b (s+t) 0 l r) := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases z : t=0
    · subst t;exact Run.refl _
    obtain ⟨i,rfl⟩ : ∃ i, t=i+2 := ⟨t-2,by omega⟩
    rw [show s+(i+2)=s+1+1+i by omega]
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ : a=0 ∧ b=1 ∨ a=1 ∧ b=0 := by omega
    · exact (Run.ofGo ((increment o 0 0 s (i+1) l r).plus (wrap o 1 (s+1) i l r))).trans
        (ih i (by omega) (s+1+1) (by omega))
    exact (Run.ofGo ((wrap o 1 s (i+1) l r).plus (increment o 0 0 (s+1) i l r))).trans
      (ih i (by omega) (s+1+1) (by omega))

theorem oddLift (odd : q%2=1) :
    Run1 (table o) (gate q 0 l (zero 3 r)) (gate (q+3) 0 l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  have h := (startL o l r (i+1)).plus (wrap o 1 1 i l r)
  have m := shifts o l r 0 1 2 i (by omega) (by decide)
  have endTest := retry o 0 0 (2+i) l r
  have test := pass o 0 (2+i) l r
  rw [Nat.mod_one] at test
  have y := found o 0 (2+i+1) l r
  rw [show 0+(2+i+1)+1=i+1+3 by omega] at y
  exact (Run1.ofGo (by omega) h).trans_run (m.trans (Run.ofGo ((endTest.plus test).plus y)))

theorem evenLift (even : q%2=0) :
    Run1 (table o) (gate q 0 l (zero 3 r)) (gate (q+3) 1 l r) := by
  have m := shifts o l r 1 0 1 q even (by decide)
  have y := found o 1 (1+q) l r
  rw [show 1+(1+q)+1=q+3 by omega] at y
  exact (Run1.ofGo (by decide) (startL o l r q)).trans_run (m.trans (Run.ofGo y))

def right (q : ℕ) (x y : Bits) := trial (q-2) 0 x y
def cut (q : ℕ) (x y : Bits) : Tape 17 := L 2 (false::x) (one (q+1) (false::y))
def endCut (q : ℕ) (x y : Bits) : Tape 17 := R 2 (one (q+1) (false::x)) (false::y)

theorem synthetic (prime : q.Prime) (odd : q%2=1) :
    Run1 (table o) (right q l (zero 6 r)) (gate (q+6) 1 l r) := by
  have f := primeTest o prime l (zero 6 r)
  have g := oddLift o l (zero 3 r) odd
  have h := evenLift o l r (by omega : (q+3)%2=0)
  exact (Run.ofGo f).trans_run1 (g.trans_run h.run)

theorem backPeek (lo : 2≤a) (hi : a+1≤n) :
    Go (table o) (n+2-a+2) (gate n a l r) (cut n l r) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+2 := ⟨a-2,by omega⟩
  have h : Go (table o) 3 (gate n (b+2) l r)
      (L 2 (one (n+1-(b+2)) (false::l)) (one (b+2) (false::r))) := by
    rfl
  have g := Go.sweepL (show act (table o) 2 true=some (true,false,2) from rfl)
    (n+1-(b+2)) (false::l) (one (b+2) (false::r))
  unfold one at g
  rw [rep_add,show n+1-(b+2)+(b+2)=n+1 by omega] at g
  exact (h.plus g).time (by omega)

theorem tip (n : ℕ) :
    Go (table o) 1 (gate n 1 l r) (endCut n l r) := by
  unfold gate
  rw [Nat.add_sub_cancel]
  rfl

theorem markerLarge (odd : q%2=1) (bad : ¬q.Prime) (m : Split.Marker q a) : 2≤a := by
  have pos := Nat.one_le_iff_ne_zero.mpr (fun e => bad (m.zero.mp e))
  by_contra! small
  have t := m.divisor
  rw [show a+1=2 by omega,Nat.dvd_iff_mod_eq_zero] at t
  omega

theorem separate (lo : 3≤q) (odd : q%2=1) :
    (q.Prime → Run1 (table o) (right q l (zero 6 r)) (endCut (q+6) l r)) ∧
    (¬q.Prime → Run1 (table o) (right q l (zero 6 r)) (cut q l (zero 6 r))) := by
  refine ⟨fun p => (synthetic o l r p odd).trans_run (Run.ofGo (tip o l r _)),?_⟩
  intro bad
  obtain ⟨m,h⟩ := check o (by omega : 2≤q) l (zero 6 r)
  exact Run1.ofGo (by omega) (h.plus (backPeek o l _ (markerLarge odd bad m) m.proper.le))

end TM17.Gather
#print axioms TM17.Gather.synthetic
#print axioms TM17.Gather.separate
