import NextReturn
/-! In the double-prime case O writes two new ones. E erases a
cell of the second block and starts the truncated trial of the even
total p+q at q-1. The output tail has length three. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Next
open Split (mark trialCost)
variable {p q : ℕ}

def accepted (p q : ℕ) (l r : Bits) :=
  gate q 0 (one (p+1) (false::false::l)) (false::r)

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go machine (bothTime p q) (pair p q (false::l) r) (accepted p q l r) := by
  have h := right hp hq.two_le (false::l) r
  rw [(test hq.two_le l r).1.zero.mpr hq] at h
  exact h

def word (r : Bits) := one 3 (false::false::r)
def joined (p q : ℕ) (l r : Bits) := trial (q-2) p (false::l) (word r)

theorem reload (p : ℕ) (hq : 3≤q) (l r : Bits) :
    Go machine 5 (accepted p q l (more r)) (post (joined p q l r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+3 := ⟨q-3,by omega⟩
  rfl

def restoreTime (p q x : ℕ) :=
  trialCost (q-2) p + rewindTime (p+q) x + (p+q+6) - 1

theorem restore (p : ℕ) (hq : 3≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ x, 0<x ∧ x≤q-2 ∧ x+1 ∣ p+q ∧
      (∀ d, x+1<d → d≤q-1 → ¬d ∣ p+q) ∧
      ∀ r, Go machine (restoreTime p q x) (post (joined p q l r))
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
  · have f : Go machine 1 (joined p q l r) (post (joined p q l r)) := rfl
    have a := g.plus (rewind pos (by omega) _ _)
    exact cancel f (by omega) (a.plus (retract (by omega : 2≤p+q) 2 l r))
  exact (maximal (y+1) (by omega) (by omega) dy).elim

theorem success (hp : p.Prime) (hq : q.Prime) (big : 3≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (more r)) (point (p+q-1) 3 l r) := by
  obtain ⟨x,_,_,_,_,g⟩ := restore p big he l
  refine ⟨bothTime p q+5+restoreTime p q x-1,by omega,fun r => ?_⟩
  exact cancel (first _ _ _ _) (by omega)
    (((doublePrime hp hq _ _).plus (reload p big l r)).plus (g r))

end TM17.Next
#print axioms TM17.Next.reload
#print axioms TM17.Next.restore
#print axioms TM17.Next.success
