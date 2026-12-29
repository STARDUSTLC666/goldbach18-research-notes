import NestPair
/-! Six moves after the sparse output give a truncated trial of p+q.
No primality premise is needed to start on that output. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Nest
open Split (mark trialCost)
variable {p q : ℕ}

def word (r : Bits) := one 4 (false::false::r)
def joined (p q : ℕ) (l r : Bits) := trial (q-2) p (false::l) (word r)
theorem reload (p : ℕ) (hq : 3≤q) (l r : Bits) :
    Go machine 6 (accepted p q l (more r)) (joined p q l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+3 := ⟨q-3,by omega⟩
  rfl

def restoreTime (p q x : ℕ) :=
  trialCost (q-2) p + rewindTime (p+q) x + (p+q-1+4)

theorem restore (p : ℕ) (hq : 3≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ x, 0<x ∧ x≤q-2 ∧ x+1 ∣ p+q ∧
      (∀ d, x+1<d → d≤q-1 → ¬d ∣ p+q) ∧
      ∀ r, Go machine (restoreTime p q x) (joined p q l r)
        (point (p+q-1) 3 l r) := by
  have witness (r : Bits) := bounded (q-2) p (p+q) (by omega) (false::l) (word r)
  obtain ⟨x,⟨dv,bd,maximal⟩,_⟩ := witness []
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) he
  refine ⟨x,pos,bd,dv,fun d a b => maximal d a (by omega),?_⟩
  intro r
  obtain ⟨y,⟨dy,by',my⟩,g⟩ := witness r
  rcases lt_trichotomy y x with lt|rfl|gt
  · exact (my (x+1) (by omega) (by omega) dv).elim
  · exact (g.plus (rewind pos (by omega) (by omega) _ _)).plus (start (by omega : 1≤p+q-1) l (word r))
  exact (maximal (y+1) (by omega) (by omega) dy).elim

theorem success (hp : p.Prime) (hq : q.Prime) (big : 3≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (more r)) (point (p+q-1) 3 l r) := by
  obtain ⟨x,_,_,_,_,g⟩ := restore p big he l
  exact ⟨bothTime p q+6+restoreTime p q x,by omega,fun r =>
    ((doublePrime hp hq l _).plus (reload p big l r)).plus (g r)⟩

end TM17.Nest
#print axioms TM17.Nest.reload
#print axioms TM17.Nest.restore
#print axioms TM17.Nest.success
