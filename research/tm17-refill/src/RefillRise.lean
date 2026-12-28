import RefillCap
/-!
# Recover the left operand by a bounded-divisor trial
At a double prime the final q+1 marks allow an inexpensive test at
divisor 2. The resulting carry is folded into a trial of p+q+2.
Only the trial bound depends on the old q. Both operands are unbounded.
-/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace TM17.Refill
open Split (trial passCost trialCost testTime mark)
variable (o0 : Slot) {p q d k u a : ℕ} (l r : Bits)

/-- Both O0 choices reach the same trial. -/
def rises (slot : Slot) (cost : ℕ) : Prop :=
  (slot=some (true,false,16) ∧ cost=7) ∨
  (slot=some (true,false,2) ∧ cost=9)

theorem fold (hp : 2≤p) (q : ℕ) :
    Go (table o0) (q+7) (L 2 (false::pre p l) (one (q+1) (false::r)))
      (trial (q+1) (p-2) (false::l) (true::r)) := by
  let x := one p (false::false::l)
  have head : Go (table o0) 3 (L 2 (false::pre p l) (one (q+1) (false::r)))
      (R 15 x (one (q+3) (false::r))) := rfl
  have sweep := Go.sweepR (show act (table o0) 15 true=some (false,true,15) from rfl)
    (q+3) x (false::r)
  have stop : Go (table o0) 1 (R 15 (zero (q+3) x) (false::r))
      (trial (q+1) (p-2) (false::l) (true::r)) := by
    unfold trial
    rw [show p-2+2=p by omega];rfl
  exact ((head.plus sweep).plus stop).time (by omega)

theorem join (hp : 2≤p) (pos : 1≤a) (hi : a+1≤q) :
    Go (table o0) (q+2-a+(q+7)) (gate q a (pre p l) r)
      (trial (q+1) (p-2) (false::l) (true::r)) :=
  (back o0 pos hi _ _).plus (fold o0 l r hp q)

theorem start {c : ℕ} (mode : rises o0 c) (hq : 3≤q) (p : ℕ) :
    Go (table o0) c (gate q 0 (pre p l) (zero 2 r))
      (trial 1 (q-2) (pre p l) (true::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+3 := ⟨q-3,by omega⟩
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

def riseTime (c q : ℕ) := passCost 1 (q-2)+3*q+12+c

/-- At this instant the tape contains p marks, q+3 zeroes, B0,
two ones and the old exterior. The cost is independent of p. -/
theorem rise {c : ℕ} (mode : rises o0 c) (hp : 2≤p) (hq : 3≤q) (odd : q%2=1) :
    Go (table o0) (riseTime c q) (gate q 0 (pre p l) (zero 2 r))
      (trial (q+2) (p-2) (false::l) (true::true::r)) := by
  have test := pass o0 1 (q-2) (pre p l) (true::r)
  rw [show (q-2)%(1+1)=1 by omega,Nat.sub_self] at test
  have y := found o0 1 (q-2+1) (pre p l) (true::r)
  rw [show 1+(q-2+1)+1=q+1 by omega] at y
  have x := join o0 l (true::r) hp (by decide : 1≤1) (by omega : 1+1≤q+1)
  have path := (((start o0 l r mode hq p).plus test).plus y).plus x
  exact path.time (by unfold riseTime;omega)

/-- After a double success the combined operand is even. Starting
with any bound at least 2 therefore suffices to force the left descent. -/
theorem reload {c : ℕ} (mode : rises o0 c) (hp : 3≤p) (hq : 3≤q)
    (leftOdd : p%2=1) (rightOdd : q%2=1) :
    Run1 (table o0) (gate q 0 (pre p l) (zero 4 r)) (entry (p+q+1) 3 0 l r) := by
  have g := rise o0 l (zero 2 r) mode (by omega : 2≤p) hq rightOdd
  have dvd : 2 ∣ p+q+2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨i,li,hi,t⟩ := cap o0 (false::l) (true::true::zero 2 r)
    (e:=q+2) (t:=p-2) (by omega) (by decide : 2≤2) (by omega) dvd
  have move := back o0 li (by omega : i+1≤p+q+2) (false::l) (true::true::zero 2 r)
  have out := restore o0 (by omega : 4≤p+q+2+1) l (true::true::zero 2 r)
  rw [show p+q+2+1-2=p+q+1 by omega] at out
  exact Run1.ofGo (by omega) (((g.plus t).plus move).plus out)

theorem reopen {c : ℕ} (mode : rises o0 c) (hp : p.Prime) (p3 : 3≤p)
    (hu : 2≤u) (hq : Nat.Prime (u+k)) (q3 : 3≤u+k) :
    Run1 (table o0) (entry p u k l (zero 4 r))
      (entry (p+(u+k)+1) 3 0 l r) := by
  obtain ⟨h,g⟩ := both o0 hp hu k l (zero 4 r)
  rw [h.zero.mpr hq] at g
  have e := hp.eq_two_or_odd
  have f := hq.eq_two_or_odd
  exact (Run.ofGo g).trans_run1
    (reload o0 l r mode p3 q3 (by omega) (by omega))
end TM17.Refill
#print axioms TM17.Refill.fold
#print axioms TM17.Refill.join
#print axioms TM17.Refill.rise
#print axioms TM17.Refill.reload
#print axioms TM17.Refill.reopen

