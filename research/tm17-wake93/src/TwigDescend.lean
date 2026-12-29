import TwigRise
/-! A right rejection carries one more mark to the right. Once a prime
is reached, these marks are already in position to begin another trial. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Twig
open Split (mark testTime)
variable {n p t : ℕ}

structure Nearest (p n : ℕ) : Prop where
  prime : p.Prime
  le : p≤n
  gap : ∀ j, p<j → j≤n → ¬j.Prime

theorem nearest (hn : 3≤n) : ∃ p, 3≤p ∧ Nearest p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ok : n.Prime
    · exact ⟨n,hn,ok,le_rfl,by intros;omega⟩
    have ne : n≠3 := fun e => ok (e.symm ▸ Nat.prime_three)
    obtain ⟨q,large,hq⟩ := ih (n-1) (by omega) (by omega)
    refine ⟨q,large,hq.prime,by have := hq.le;omega,?_⟩
    intro j lo hi
    by_cases eq : j=n
    · exact eq.symm ▸ ok
    exact hq.gap j lo (by omega)

theorem descend (h : Nearest p n) (l r : Bits) :
    Run machine (front n l r) (front p l (one (n-p) r)) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    have hp := h.prime.two_le
    rcases h.le.eq_or_lt with eq|lt
    · subst n
      rw [Nat.sub_self]
      exact Run.refl _
    have bad := h.gap n lt le_rfl
    have first := (start (by omega : 1≤n) l r).plus (retract (by omega) bad l _)
    have b : Nearest p (n-1) :=
      ⟨h.prime,by omega,fun j lo hi => h.gap j lo (by omega)⟩
    have last := ih (n-1) (by omega) b (true::r)
    unfold one at last
    rw [rep_push,show n-1-p+1=n-p by omega] at last
    exact (Run.ofGo first).trans last

theorem lastPrime (hp : p.Prime) (l r : Bits) :
    Run1 machine (front p l r) (gate p 0 (false::l) (true::r)) :=
  Run1.ofGo (by omega : 0<p+3+testTime p)
    ((start (by have := hp.two_le;omega) _ _).plus (primeExit hp _ _))

theorem push (h : Nearest p n) (e : n=p+t+1) (l r : Bits) :
    Run1 machine (front n l (false::r)) (front t (frame p l) r) := by
  have a := descend h l (false::r)
  rw [show n-p=t+1 by omega] at a
  have b := lastPrime h.prime l (one (t+1) (false::r))
  have c : Go machine 1
      (gate p 0 (false::l) (true::one (t+1) (false::r)))
      (front t (frame p l) r) := rfl
  exact a.trans_run1 (b.trans_run (Run.ofGo c))

theorem splitOdd (hn : 3≤n) (odd : n%2=1) (bad : ¬n.Prime) :
    ∃ p t, Nearest p n ∧ n=p+t+1 ∧ p%2=1 ∧ t%2=1 ∧ 1≤t ∧ t<n ∧
      ∀ l r, Run1 machine (front n l (false::r)) (front t (frame p l) r) := by
  obtain ⟨p,hp,h⟩ := nearest hn
  have ne : p≠n := fun e => bad (e ▸ h.prime)
  obtain ⟨k,hk⟩ := h.prime.odd_of_ne_two (by omega)
  have := h.le
  exact ⟨p,n-p-1,h,by omega,by omega,by omega,by omega,by omega,push h (by omega)⟩

theorem alarm (hp : p.Prime) (hq : Nearest t n) (e : n=t+2) (l r : Bits) :
    Run1 machine (point p n l (false::false::r)) (finish (frame t (frame p l)) r) := by
  have a := Run.ofGo (next hp n l (false::false::r))
  have b := push hq (show n=t+1+1 by omega) (frame p l) (false::false::r)
  exact (a.trans_run1 b).trans_run (Run.ofGo (short _ _))

end TM17.Twig
#print axioms TM17.Twig.push
#print axioms TM17.Twig.splitOdd
#print axioms TM17.Twig.alarm
