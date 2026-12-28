import RecoverMove
/-! The free action Q0 is reached two steps after a double success.
When u=1 the input does not encode a full right trial. Instead K0 sends
the controller directly to a marker-shaped gate, even when q is prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Recover
open Split (testTime mark)
variable (q0 : Slot) {p q u k : ℕ}

def report (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 16 (true::false::one (q+1) (false::pre p l)) (false::r)

theorem win (hp : p.Prime) (hu : 2≤u) (hq : Nat.Prime (u+k)) (l r : Bits) :
    Go (table q0) (bothTime p (u+k)+2) (entry p u k l (false::false::r))
      (report p (u+k) l r) := by
  obtain ⟨h,g⟩ := both q0 hp hu k l (false::false::r)
  rw [h.zero.mpr hq] at g
  exact g.plus (by rfl)

def thinTime (p : ℕ) := testTime p+3+3+(2*p+8)

theorem thin (hp : p.Prime) (p4 : 4≤p) (pos : 1≤k) (l r : Bits) :
    Go (table q0) (thinTime p) (entry p 1 k l r)
      (entry (p-2) 1 (k+2) l r) := by
  have g := primeTest q0 hp (false::l) (code 1 k r)
  have d : Go (table q0) 3 (R 3 (pre p l) (false::code 1 k r))
      (gate (k+1) k (pre p l) r) := by
    unfold gate
    rw [show k+1+1-k=2 by omega];rfl
  have ret := back q0 pos (by omega : k+1≤k+1) (pre p l) r
  rw [show k+1+2-k=3 by omega] at ret
  exact ((g.plus d).plus ret).plus (older q0 p4 (k+1) l r)

theorem rightAndLeft (hp : p.Prime) (p4 : 4≤p) (hu : 2≤u)
    (bad : ¬Nat.Prime (u+k)) (gap : ¬Nat.Prime (p-2)) (l r : Bits) :
    Go (table q0) (rightTime p (u+k)+leftTime (p-2))
      (entry p u k l r) (entry (p-3) 2 (u+k+1) l r) := by
  have h := right q0 hp p4 hu bad l r
  exact h.plus (left q0 (by omega) gap _ _ _ _)

theorem thinAndLeft (hp : p.Prime) (p4 : 4≤p) (pos : 1≤k)
    (gap : ¬Nat.Prime (p-2)) (l r : Bits) :
    Go (table q0) (thinTime p+leftTime (p-2))
      (entry p 1 k l r) (entry (p-3) 2 (k+2) l r) := by
  have h := thin q0 hp p4 pos l r
  exact h.plus (left q0 (by omega) gap _ _ _ _)

end TM17.Recover
#print axioms TM17.Recover.win
#print axioms TM17.Recover.thin
#print axioms TM17.Recover.rightAndLeft
#print axioms TM17.Recover.thinAndLeft

