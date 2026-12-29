import BeaconSingle
/-!
An alternative four-cell block when n+1 is prime. The only extra physical
mark is at the second position of the block. All proofs until the final
complement use Beacon17's logical alphabet. Adapted from BeaconTwo.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Beacon.Pulse
open Split (mark testTime trialCost)
variable {p q n : ℕ}

def pulse (r : Bits) := true::false::true::true::r
def near (p : ℕ) (l r : Bits) :=
  focus p (true::l) (false::false::pulse r)

/-- The changed second bit of the guard is invisible until after the
test of p. The first 13 steps from the prime gate regenerate the
three-run probe, without ever using q=1 as a valid trial. -/
theorem pulseGate (p : ℕ) (l r : Bits) :
    Go machine 13 (gate p 0 (true::l) (false::false::pulse r))
      (probe 3 (zero (p+1) (true::true::l)) (true::r)) := rfl

theorem carry (hp : p.Prime) (large : 3≤p) (l r : Bits) :
    Go machine (testTime p+13+(4+3+2)+(2*p+3)) (near p l r) (point (p-1) 4 l r) := by
  have g := (test hp.two_le (true::l) (false::false::pulse r)).2
  rw [(test hp.two_le [] []).1.zero.mpr hp] at g
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact ((g.plus (pulseGate p l r)).plus
    (twoShift p 3 (true::l) r)).plus (reset large _ _)

theorem transferPulse (hq : 2≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ t, ∀ r, Go machine t (accepted p q l (pulse r))
      (near (p+q+1) l r) := by
  have witness (r : Bits) := bounded q p (p+q+2) (by omega) (true::l) (false::pulse r)
  obtain ⟨x,⟨dv,bd,maximal⟩,_⟩ := witness []
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) (by omega)
  refine ⟨transferTime p q x,?_⟩
  intro r
  obtain ⟨y,⟨dy,by',my⟩,g⟩ := witness r
  rcases lt_trichotomy y x with lt|rfl|gt
  · exact (my (x+1) (by omega) (by omega) dv).elim
  · have h1 := (reload p q l (pulse r)).plus g
    have h2 := h1.plus (seek pos (by omega) _ _)
    have h3 := h2.plus (oneMark (p+q+2) (true::l) (pulse r))
    exact h3.plus (reset (by omega : 3≤p+q+2) _ _)
  exact (maximal (y+1) (by omega) (by omega) dy).elim


theorem jump (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q)
    (guard : (p+q+1).Prime) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (pulse r)) (point (p+q) 4 l r) := by
  obtain ⟨t,path⟩ := transferPulse hq.two_le he (p:=p) l
  have large := hp.two_le
  refine ⟨_,?_,fun r => ((doublePrime hp hq l (pulse r)).plus (path r)).plus
    (carry guard (by omega) l r)⟩
  omega

theorem completePulse (hp : 2≤p) (hq : 2≤q) (he : 2∣p+q)
    (guard : (p+q+1).Prime) (yes : Remaining p q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (pulse r)) (point (p+q) 4 l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · exact jump ok.1 ok.2 he guard l
    have large : 3≤p := by
      by_contra! small
      obtain ⟨a,b,ha,hb,e,le⟩ := yes
      exact ok ⟨(show a=p by have := ha.two_le;omega) ▸ ha,(show b=q by
        have := ha.two_le;omega) ▸ hb⟩
    obtain ⟨i,hi,first⟩ := decline large hq ok l
    obtain ⟨j,hj,last⟩ := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
      (by omega) (by rw [show p-1+(q+1)+1=p+q+1 by omega];exact guard)
      ((remove hp ok).mp yes)
    rw [show p-1+(q+1)=p+q by omega] at last
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

/-- The skipped test is (n−3,3). Swapping the two primes puts any
witness in the surviving range as soon as n ≥ 8. -/
theorem four (hn : 8≤n) : Remaining (n-4) 4 ↔ Has n := by
  constructor
  · rintro ⟨a,b,ha,hb,eq,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  rintro ⟨a,b,ha,hb,eq⟩
  by_cases big : 4≤b
  · exact ⟨a,b,ha,hb,by omega,big⟩
  exact ⟨b,a,hb,ha,by omega,by omega⟩

end TM17.Beacon.Pulse
#print axioms TM17.Beacon.Pulse.carry
#print axioms TM17.Beacon.Pulse.completePulse
#print axioms TM17.Beacon.Pulse.four
