import FullCore
/-! On a right operand 9, the restored operand is 11 with its complete
input.  The next left test has divisor bound (p−2)−1 for every p≥5. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Nine
open Cap (entry payload gate time Marker gain)
variable {p q d u v a : ℕ}

def cost (p q d a : ℕ) := time p d + (q+1) + time q (q-1) + (2*p+(q-a)+8)

theorem right (hp : p.Prime) (large : 5≤p) (lo : 1≤d) (hi : d<p)
    (odd : ¬2∣q) (bad : ¬q.Prime) (eq : q=u+v+2) (l r : Bits) :
    ∃ a, Marker q (q-1) a ∧ 2≤a ∧
      Go machine (cost p q d a) (entry p d (false::l) (payload u v r))
        (entry (p-2) (p-3) l (payload 0 (q-a+2) (one (a-2) (false::r)))) := by
  have first := Cap.passPrime (Cap.ctl control) hp lo hi (false::l) (payload u v r)
  have shift := Cap.startRight control eq p (false::l) r
  obtain ⟨b,m,g⟩ := Cap.rejected (Cap.ctl control) (show q-1<q by omega)
    (by omega) (Cap.full (by omega)) bad (one p (false::false::l)) r
  have ha : 2≤b+1 := by
    by_contra! small
    have h := m.divisor
    rw [show b+1+1=2 by omega] at h
    exact odd h
  have bound := m.below
  exact ⟨b+1,m,ha,((first.plus shift).plus g).plus (restore large ha (by omega) l r)⟩

theorem markerNine (h : Marker 9 (9-1) a) : a=2 := by
  have lo : 3≤a+1 := by
    by_contra! small
    exact h.maximal 3 small (by decide) (by decide)
  have hi := h.below
  have e := h.divisor
  have cases : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact absurd e (by decide)

theorem cleanIff (hq : 2≤q) (odd : ¬2∣q) (h : Marker q (q-1) a) :
    a=2 ↔ q=9 := by
  refine ⟨?_,fun eq => markerNine (eq ▸ h)⟩
  intro e
  subst a
  obtain ⟨k,eq⟩ := h.divisor
  have bound := h.below
  have le : k≤3 := by
    by_contra! big
    exact h.maximal k big (by omega) ⟨3,by rw [Nat.mul_comm];exact eq⟩
  omega

theorem nine (hp : p.Prime) (large : 5≤p) (lo : 1≤d) (hi : d<p)
    (eq : 9=u+v+2) (l r : Bits) :
    Go machine (cost p 9 d 2) (entry p d (false::l) (payload u v r))
      (entry (p-2) (p-3) l (payload 0 9 (false::r))) := by
  obtain ⟨a,m,_,h⟩ := right hp large lo hi (by decide : ¬2∣9) (by decide) eq l r
  rw [markerNine m] at h
  exact h

/-- When p−2 is prime, go through 11 to the next even row.
Its first candidate is (p+9,2) with bound 11. -/
theorem reset (hp : p.Prime) (large : 5≤p) (lo : 1≤d) (hi : d<p)
    (eq : 9=u+v+2) (prime : (p-2).Prime) (l r : Bits) :
    Go machine (cost p 9 d 2 + gain (p-2) 11 (p-3))
      (entry p d (false::l) (payload u v r))
      (entry (p+9) 11 l (true::false::r)) := by
  have g := Cap.doublePrime control prime (by decide : Nat.Prime 11)
    (by omega : 1≤p-3) (by omega) (show 11=0+9+2 from rfl) l r
  rw [show p-2+11=p+9 by omega] at g
  exact (nine hp large lo hi eq l r).plus g

theorem detect (hp : p.Prime) (large : 5≤p) (lo : 1≤d) (hi : d<p)
    (eq : 9=u+v+2) (bad : ¬(p-2).Prime) (l r : Bits) :
    ∃ b, Marker (p-2) (p-3) (b+1) ∧
      Go machine (cost p 9 d 2 + time (p-2) (p-3))
        (entry p d (false::l) (payload u v r))
        (gate (p-2) (b+1) l (payload 0 9 (false::r))) := by
  obtain ⟨b,m,g⟩ := Cap.rejected (Cap.ctl control) (show p-3<p-2 by omega)
    (by omega) (Cap.full (by omega)) bad l (payload 0 9 (false::r))
  exact ⟨b,m,(nine hp large lo hi eq l r).plus g⟩

end TM17.Nine
#print axioms TM17.Nine.right
#print axioms TM17.Nine.cleanIff
#print axioms TM17.Nine.nine
#print axioms TM17.Nine.reset
#print axioms TM17.Nine.detect
